module
public import Mathlib

@[expose] public section

/-! Source module: ThermalFrontier -/
noncomputable section
open scoped BigOperators
open Set

namespace HeatCeiling

def f (s : ℝ) : ℝ := 1 / (1 + Real.exp s)
def L (u : ℝ) : ℝ := Real.log (u / (1-u))
def i (s u : ℝ) : ℝ := (u-f s) * L u
def q (s u : ℝ) : ℝ := s * (u-f s)
def h (s u lam : ℝ) : ℝ := q s u - lam * i s u

theorem f_pos (s : ℝ) : 0 < f s := by unfold f; positivity

theorem f_le_half {s : ℝ} (hs : 0 ≤ s) : f s ≤ 1/2 := by
  unfold f
  have he : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

theorem f_antitone : Antitone f := by
  intro s Y hs
  unfold f
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem h_factor (s u lam : ℝ) : h s u lam = (u-f s)*(s-lam*L u) := by
  unfold h q i
  ring

theorem h_half_nonneg {s lam : ℝ} (hs : 0 ≤ s) : 0 ≤ h s (1/2) lam := by
  have hL : L (1/2) = 0 := by norm_num [L]
  rw [h_factor,hL,mul_zero,sub_zero]
  exact mul_nonneg (sub_nonneg.mpr (f_le_half hs)) hs

/-- Uniform support function dominance: all smaller bath entropies are bounded by
a state of the maximum-entropy bath, without constructing an inverse branch. -/
theorem support_dominance {s Y u lam : ℝ} (hs : 0 ≤ s) (hsY : s ≤ Y)
    (hu : 0 < u) (hu1 : u < 1) (hlam : 0 ≤ lam) :
    ∃ v ∈ Ioo (0:ℝ) 1, h s u lam ≤ h Y v lam := by
  have hY : 0 ≤ Y := hs.trans hsY
  by_cases huf : u ≤ f s
  · refine ⟨1/2, by norm_num, ?_⟩
    have hu2 : u ≤ 1/2 := huf.trans (f_le_half hs)
    have hL : L u ≤ 0 := by
      unfold L
      apply Real.log_nonpos (by positivity)
      exact (div_le_one (by linarith : 0 < 1-u)).2 (by linarith)
    exact (by
      rw [h_factor]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huf)
        (sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hlam hL) hs))
      : h s u lam ≤ 0).trans (h_half_nonneg hY)
  by_cases hb : s-lam*L u ≤ 0
  · refine ⟨1/2, by norm_num, ?_⟩
    exact (by rw [h_factor]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hb
      : h s u lam ≤ 0).trans (h_half_nonneg hY)
  · refine ⟨u, ⟨hu,hu1⟩, ?_⟩
    rw [h_factor,h_factor]
    exact mul_le_mul (by linarith [f_antitone hsY])
      (by linarith) (by linarith) (by linarith [f_antitone hsY])

def D (f0 u : ℝ) : ℝ := Real.log u - Real.log (1-u) + (u-f0)/(u*(1-u))
def D2 (f0 u : ℝ) : ℝ := (u*(1-2*f0)+f0)/(u^2*(1-u)^2)

theorem i_eq (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    i s u = (u-f s)*(Real.log u-Real.log (1-u)) := by
  rw [i,L,Real.log_div hu.ne' (by linarith)]

theorem i_deriv (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (i s) (D (f s) u) u := by
  have h0 : u ≠ 0 := hu.ne'
  have h1 : 1-u ≠ 0 := by linarith
  have hlog := (Real.hasDerivAt_log h0).sub
    ((Real.hasDerivAt_log h1).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)))
  have hm := ((hasDerivAt_id u).sub_const (f s)).mul hlog
  have heq : (1:ℝ)*(Real.log u-Real.log (1-u)) +
      (u-f s)*(u⁻¹ - (1-u)⁻¹ * (0-1)) = D (f s) u := by
    unfold D
    field_simp; ring
  change HasDerivAt (fun v : ℝ => (v-f s)*(Real.log v-Real.log (1-v)))
    (1*(Real.log u-Real.log (1-u))+(u-f s)*(u⁻¹-(1-u)⁻¹*(0-1))) u at hm
  rw [heq] at hm
  apply hm.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu hu1] with v hv
  exact i_eq s v hv.1 hv.2

theorem D_deriv (f0 u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (D f0) (D2 f0 u) u := by
  have h0 : u ≠ 0 := hu.ne'
  have h1 : 1-u ≠ 0 := by linarith
  have hlog := (Real.hasDerivAt_log h0).sub
    ((Real.hasDerivAt_log h1).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)))
  have hdiv := ((hasDerivAt_id u).sub_const f0).div
    ((hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))) (mul_ne_zero h0 h1)
  have hm := hlog.add hdiv
  change HasDerivAt (D f0) _ u at hm
  convert hm using 1
  unfold D2
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  field_simp; ring

theorem D2_pos {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) (hu1 : u < 1) :
    0 < D2 (f s) u := by
  unfold D2
  have hF := f_pos s
  have hf2 : 0 ≤ 1-2*f s := by linarith [f_le_half hs]
  exact div_pos (by nlinarith [mul_nonneg hu.le hf2]) (by positivity)

theorem i_convex {s : ℝ} (hs : 0 ≤ s) : ConvexOn ℝ (Ioo (0:ℝ) 1) (i s) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
    (f' := D (f s)) (f'' := D2 (f s))
  · exact fun u hu => (i_deriv s u hu.1 hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact (i_deriv s u hu.1 hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact (D_deriv (f s) u hu.1 hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact (D2_pos hs hu.1 hu.2).le

theorem i_tangent {s u v : ℝ} (hs : 0 ≤ s) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    i s u + D (f s) u * (v-u) ≤ i s v := by
  rcases lt_trichotomy u v with h | rfl | h
  · have hsec := (i_convex hs).le_slope_of_hasDerivAt hu hv h (i_deriv s u hu.1 hu.2)
    rw [slope_def_field] at hsec
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hsec
    linarith
  · simp
  · have hsec := (i_convex hs).slope_le_of_hasDerivAt hv hu h (i_deriv s u hu.1 hu.2)
    rw [slope_def_field] at hsec
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hsec
    nlinarith

/-- For every population on the increasing branch (strictly positive slope),
the exact exposed supporting line is attained by a qubit with bath entropy Y. -/
theorem sharp_support {Y u : ℝ} (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1)
    (hd : 0 < D (f Y) u) {s v : ℝ} (hs : 0 ≤ s) (hsY : s ≤ Y)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    h s v (Y/D (f Y) u) ≤ h Y u (Y/D (f Y) u) := by
  have hlam : 0 ≤ Y/D (f Y) u := by positivity
  obtain ⟨w,hw,hle⟩ := support_dominance hs hsY hv.1 hv.2 hlam
  apply hle.trans
  have ht := i_tangent hY.le hu hw
  have hm := mul_le_mul_of_nonneg_left ht hlam
  have hdne := hd.ne'
  have hh : (Y/D (f Y) u)*D (f Y) u = Y := by field_simp
  have he : (Y / D (f Y) u) * (i Y u + D (f Y) u * (w-u))
      = (Y / D (f Y) u)*i Y u + Y*(w-u) := by rw [mul_add, ← mul_assoc, hh]
  rw [he] at hm
  unfold h q
  nlinarith

/-- Finite convex-mixture ceiling with missing weight at (0,0). -/
theorem sharp_mixture {α : Type*} [Fintype α] (ν s v : α → ℝ) {Y u : ℝ}
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hn : ∀ a, 0 ≤ ν a) (hbudget : ∑ a, ν a ≤ 1)
    (hs : ∀ a, 0 ≤ s a) (hsY : ∀ a, s a ≤ Y)
    (hv : ∀ a, v a ∈ Ioo (0:ℝ) 1) :
    (∑ a, ν a*q (s a) (v a)) - (Y/D (f Y) u)*(∑ a, ν a*i (s a) (v a))
      ≤ h Y u (Y/D (f Y) u) := by
  have hp : 0 ≤ h Y u (Y/D (f Y) u) :=
    (h_half_nonneg (lam := Y/D (f Y) u) hY.le).trans
      (sharp_support hY hu hd hY.le le_rfl (by norm_num : (1/2:ℝ) ∈ Ioo 0 1))
  calc
    _ = ∑ a, ν a*h (s a) (v a) (Y/D (f Y) u) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      unfold h
      ring
    _ ≤ ∑ a, ν a*h Y u (Y/D (f Y) u) := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (sharp_support hY hu hd (hs a) (hsY a) (hv a)) (hn a)
    _ = (∑ a, ν a) * h Y u (Y/D (f Y) u) := by rw [Finset.sum_mul]
    _ ≤ _ := by calc
      _ ≤ 1 * h Y u (Y/D (f Y) u) := mul_le_mul_of_nonneg_right hbudget hp
      _ = _ := one_mul _

/-- Unnormalised additive bath budget, including the physical zero-budget case. -/
theorem sharp_budget {α : Type*} [Fintype α] (c s v : α → ℝ) {Γ Y u : ℝ}
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hn : ∀ a, 0 ≤ c a) (hbudget : ∑ a, c a ≤ Γ)
    (hs : ∀ a, 0 ≤ s a) (hsY : ∀ a, s a ≤ Y)
    (hv : ∀ a, v a ∈ Ioo (0:ℝ) 1) :
    (∑ a, c a*q (s a) (v a)) - (Y/D (f Y) u)*(∑ a, c a*i (s a) (v a))
      ≤ Γ * h Y u (Y/D (f Y) u) := by
  have hp : 0 ≤ h Y u (Y/D (f Y) u) :=
    (h_half_nonneg (lam := Y/D (f Y) u) hY.le).trans
      (sharp_support hY hu hd hY.le le_rfl (by norm_num : (1/2:ℝ) ∈ Ioo 0 1))
  calc
    _ = ∑ a, c a*h (s a) (v a) (Y/D (f Y) u) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      unfold h
      ring
    _ ≤ ∑ a, c a*h Y u (Y/D (f Y) u) := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (sharp_support hY hu hd (hs a) (hsY a) (hv a)) (hn a)
    _ = (∑ a, c a) * h Y u (Y/D (f Y) u) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hp

theorem f_exp_neg (s : ℝ) :
    f s = Real.exp (-s)/(1+Real.exp (-s)) := by
  unfold f
  rw [Real.exp_neg]
  have he : 0 < Real.exp s := Real.exp_pos _
  field_simp; ring

def pop (a b : ℝ) : ℝ := b/(a+b)
def weight (s a b w : ℝ) : ℝ := (1+Real.exp (-s))*w*(a+b)
def current (s a b w : ℝ) : ℝ := w*(b-Real.exp (-s)*a)

theorem pop_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pop a b ∈ Ioo (0:ℝ) 1 := by
  unfold pop
  refine ⟨by positivity, ?_⟩
  apply (div_lt_one (by positivity : 0 < a+b)).2
  linarith

theorem split_current (s a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    weight s a b w * (pop a b - f s) = current s a b w := by
  rw [f_exp_neg]
  unfold weight pop current
  have hp : 0 < 1+Real.exp (-s) := by positivity
  have hab : 0 < a+b := by positivity
  field_simp; ring

theorem split_logit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    L (pop a b) = Real.log (b/a) := by
  unfold L pop
  have hab : 0 < a+b := by positivity
  congr 1
  field_simp [ha.ne', hab.ne']; ring

theorem spectral_pair_terms (s a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    weight s a b w * q s (pop a b) = s*current s a b w ∧
    weight s a b w * i s (pop a b) = current s a b w * Real.log (b/a) := by
  constructor
  · unfold q
    rw [mul_comm s, ← mul_assoc, split_current s a b w ha hb]
    ring
  · unfold i
    rw [← mul_assoc, split_current s a b w ha hb, split_logit a b ha hb]

/-- Exact finite eigenbasis-current theorem with actual unnormalised pair
weights and entropy logarithms. The source of the budget remains explicit. -/
theorem spectral_current_ceiling {α : Type*} [Fintype α]
    (s a b w : α → ℝ) {Γ Y u : ℝ} (hY : 0 < Y)
    (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, 0 ≤ s x) (hsY : ∀ x, s x ≤ Y)
    (hbudget : ∑ x, weight (s x) (a x) (b x) (w x) ≤ Γ) :
    (∑ x, s x * current (s x) (a x) (b x) (w x)) -
      (Y/D (f Y) u)*(∑ x, current (s x) (a x) (b x) (w x)*Real.log (b x/a x))
      ≤ Γ*h Y u (Y/D (f Y) u) := by
  have hh := sharp_budget (fun x => weight (s x) (a x) (b x) (w x)) s
    (fun x => pop (a x) (b x)) hY hu hd (fun x => by have hax := ha x; have hbx := hb x; have hwx := hw x; unfold weight; positivity)
    hbudget hs hsY (fun x => pop_mem (ha x) (hb x))
  simpa only [(spectral_pair_terms _ _ _ _ (ha _) (hb _)).1,
    (spectral_pair_terms _ _ _ _ (ha _) (hb _)).2] using hh

/-- The zero-entropy-rate tangent point u = 1/2. -/
theorem D_half {Y : ℝ} (hY : 0 < Y) :
    D (f Y) (1/2) = 2 - 4*f Y ∧ 0 < D (f Y) (1/2) := by
  have hF : f Y < 1/2 := by
    unfold f
    apply one_div_lt_one_div_of_lt (by norm_num)
    have : 1 < Real.exp Y := by simpa using Real.exp_lt_exp.mpr hY
    linarith
  constructor <;> norm_num [D] <;> linarith

/-- Universal purification constant expressed without adding a Lambert-W library. -/
theorem logit_global_lower {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hveq : Real.log v = -1-v) : -v ≤ u*L u := by
  let t := u/(1-u)
  have ht : 0 < t := by unfold t; positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0 < v/t by positivity)
  rw [Real.log_div hv.ne' ht.ne', hveq] at hlog
  have hm := (le_div_iff₀ ht).mp (show -1-v-Real.log t+1 ≤ v/t by linarith)
  have htarget : -v*(1+t) ≤ t*Real.log t := by
    nlinarith [hm]
  have huEq : u = t/(1+t) := by
    dsimp [t]
    field_simp; ring
  have hp : 0 < 1+t := by positivity
  have hL : L u = Real.log t := rfl
  rw [hL, huEq]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).mpr htarget

theorem purification_universal {s u v : ℝ} (hs : 0 ≤ s)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hveq : Real.log v = -1-v) : -v ≤ i s u := by
  by_cases hu2 : u ≤ 1/2
  · have hL : L u ≤ 0 := by
      unfold L
      apply Real.log_nonpos (by positivity)
      apply (div_le_one (by linarith : 0 < 1-u)).mpr
      linarith
    have hmul := mul_le_mul_of_nonpos_right (show u-f s ≤ u by linarith [f_pos s]) hL
    exact (logit_global_lower hu hu1 hv hveq).trans hmul
  · have hL : 0 ≤ L u := by
      unfold L
      apply Real.log_nonneg
      exact (le_div_iff₀ (by linarith : 0 < 1-u)).mpr (by linarith)
    exact (neg_nonpos.mpr hv.le).trans (mul_nonneg (by linarith [f_le_half hs]) hL)

end HeatCeiling

#print axioms HeatCeiling.support_dominance
#print axioms HeatCeiling.i_deriv
#print axioms HeatCeiling.D_deriv
#print axioms HeatCeiling.i_convex
#print axioms HeatCeiling.sharp_support
#print axioms HeatCeiling.sharp_mixture
#print axioms HeatCeiling.sharp_budget
#print axioms HeatCeiling.spectral_pair_terms
#print axioms HeatCeiling.spectral_current_ceiling
#print axioms HeatCeiling.D_half
#print axioms HeatCeiling.purification_universal

end

/-! Source module: ThermalMatrixBridge -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set

namespace HeatCeiling

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

def bathBudgetMatrix (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    ∑ k, ((1+Real.exp (-s k) : ℝ) : ℂ) • ((K k)ᴴ * K k + K k * (K k)ᴴ)

def bathDiagonal (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (j : ι) : ℝ :=
    ∑ k, (1+Real.exp (-s k)) *
      ((∑ x, Complex.normSq (K k x j)) + ∑ x, Complex.normSq (K k j x))

omit [DecidableEq ι] in
theorem diagonal_budget_identity (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (j : ι) :
    (bathBudgetMatrix s K j j).re = bathDiagonal s K j := by
  classical
  unfold bathBudgetMatrix bathDiagonal
  simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have hc : (∑ x, star (K k x j) * K k x j) =
      ((∑ x, Complex.normSq (K k x j)) : ℂ) := by
    simp [← Complex.normSq_eq_conj_mul_self]
  have hr : (∑ x, K k j x * star (K k j x)) =
      ((∑ x, Complex.normSq (K k j x)) : ℂ) := by
    simp [Complex.mul_conj]
  rw [Complex.star_def] at hc hr
  rw [hc,hr]
  rw [smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A matrix diagonal entry cannot exceed the Euclidean operator norm. -/
theorem diagonal_re_le_operatorNorm (A : Matrix ι ι ℂ) (j : ι) :
    (A j j).re ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e]
  have hv := A.l2_opNorm_mulVec e
  rw [he, mul_one] at hv
  have hcoord := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)) j
  have hcol : ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)) j = A j j := by
    change (A *ᵥ e.ofLp) j = A j j
    dsimp [e]
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol] at hcoord
  exact (Complex.re_le_norm _).trans (hcoord.trans hv)

omit [DecidableEq ι] in
/-- Coefficient identity for actual complex jump matrices and full-rank probability
vector, not a free assumption of normalized weights. -/
theorem total_weights_eq_diagonal (s : κ → ℝ) (K : κ → Matrix ι ι ℂ)
    (p : ι → ℝ) :
    (∑ (j : κ × ι × ι), weight (s j.1) (p j.2.1) (p j.2.2)
        (Complex.normSq (K j.1 j.2.1 j.2.2))) =
      ∑ j, p j * bathDiagonal s K j := by
  classical
  simp only [Fintype.sum_prod_type,weight,bathDiagonal]
  calc
    _ = ∑ k, ∑ x, ∑ y,
        ((1+Real.exp (-s k)) * p x * Complex.normSq (K k x y) +
         (1+Real.exp (-s k)) * p y * Complex.normSq (K k x y)) := by
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    _ = (∑ k, ∑ x, ∑ y, (1+Real.exp (-s k)) * p x * Complex.normSq (K k x y)) +
        (∑ k, ∑ y, ∑ x, (1+Real.exp (-s k)) * p y * Complex.normSq (K k x y)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
    _ = (∑ x, ∑ k, ∑ y, (1+Real.exp (-s k)) * p x * Complex.normSq (K k x y)) +
        (∑ y, ∑ k, ∑ x, (1+Real.exp (-s k)) * p y * Complex.normSq (K k x y)) := by
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      rw [add_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [Finset.mul_sum, mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro y _
        ring
      · apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro y _
        ring

theorem matrix_budget_bound (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hpsum : ∑ j,p j = 1) :
    (∑ (j : κ × ι × ι), weight (s j.1) (p j.2.1) (p j.2.2)
        (Complex.normSq (K j.1 j.2.1 j.2.2))) ≤ ‖bathBudgetMatrix s K‖ := by
  rw [total_weights_eq_diagonal]
  calc
    _ ≤ ∑ j,p j*‖bathBudgetMatrix s K‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hp j)
      rw [← diagonal_budget_identity]
      exact diagonal_re_le_operatorNorm _ _
    _ = _ := by rw [← Finset.sum_mul,hpsum,one_mul]

def spectralHeat (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ) : ℝ :=
  ∑ j : κ × ι × ι, s j.1 * current (s j.1) (p j.2.1) (p j.2.2)
    (Complex.normSq (K j.1 j.2.1 j.2.2))

def spectralEntropy (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ) : ℝ :=
  ∑ j : κ × ι × ι, current (s j.1) (p j.2.1) (p j.2.2)
    (Complex.normSq (K j.1 j.2.1 j.2.2)) * Real.log (p j.2.2/p j.2.1)

/-- Actual matrix data of arbitrary finite dimension, in the state eigenbasis.
The entropy velocity here is the literal spectral current form, not an assumed
entropy inequality or a qubit mixture. The derivative identification for an
arbitrary noncommuting density-matrix path is a separate analytic bridge. -/
theorem matrix_spectral_ceiling (s : κ → ℝ) (K : κ → Matrix ι ι ℂ)
    (p : ι → ℝ) {Y u : ℝ} (hY : 0 < Y)
    (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hp : ∀ j, 0 < p j) (hpsum : ∑ j,p j = 1)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    spectralHeat s K p - (Y/D (f Y) u)*spectralEntropy s K p
      ≤ ‖bathBudgetMatrix s K‖ * h Y u (Y/D (f Y) u) := by
  exact spectral_current_ceiling (fun j : κ × ι × ι => s j.1)
    (fun j : κ × ι × ι => p j.2.1) (fun j : κ × ι × ι => p j.2.2)
    (fun j : κ × ι × ι => Complex.normSq (K j.1 j.2.1 j.2.2))
    hY hu hd (fun j => hp _) (fun j => hp _) (fun j => Complex.normSq_nonneg _)
    (fun j => hs _) (fun j => hsY _) (matrix_budget_bound s K p (fun j => (hp j).le) hpsum)

end HeatCeiling

#print axioms HeatCeiling.diagonal_budget_identity
#print axioms HeatCeiling.diagonal_re_le_operatorNorm
#print axioms HeatCeiling.total_weights_eq_diagonal
#print axioms HeatCeiling.matrix_budget_bound
#print axioms HeatCeiling.matrix_spectral_ceiling

end

/-! Source module: ThermalLindbladDiagonal -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set

namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalDensity (p : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun j => (p j : ℂ))
def dissipator (K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    K * ρ * Kᴴ - (1/2:ℂ) • (Kᴴ*K*ρ + ρ*(Kᴴ*K))

theorem paired_gain_diagonal (K : Matrix ι ι ℂ) (p : ι → ℝ) (j : ι) :
    ((K * diagonalDensity p * Kᴴ) j j).re = ∑ y, p y * Complex.normSq (K j y) := by
  rw [Matrix.mul_apply]
  simp only [diagonalDensity, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show K j y * ↑(p y) * star (K j y) = ↑(p y)*(K j y*star (K j y)) by ring]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,Complex.ofReal_re]

omit [DecidableEq ι] in
theorem gram_diag_re (K : Matrix ι ι ℂ) (j : ι) :
    ((Kᴴ * K) j j).re = ∑ y, Complex.normSq (K y j) := by
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply,← Complex.normSq_eq_conj_mul_self, Complex.re_sum]

theorem dissipator_diag_re (K : Matrix ι ι ℂ) (p : ι → ℝ) (j : ι) :
    (dissipator K (diagonalDensity p) j j).re =
      (∑ y, p y*Complex.normSq (K j y))-p j*(∑ y, Complex.normSq (K y j)) := by
  unfold dissipator
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Complex.sub_re]
  rw [paired_gain_diagonal]
  simp only [diagonalDensity, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h : (Kᴴ*K) j j * ↑(p j) + ↑(p j)*(Kᴴ*K) j j =
    (2:ℂ)*↑(p j)*(Kᴴ*K) j j := by ring
  rw [h, smul_eq_mul]
  rw [show (1/2:ℂ) * (2*↑(p j)*(Kᴴ*K) j j) = ↑(p j)*(Kᴴ*K) j j by ring]
  rw [Complex.re_ofReal_mul,gram_diag_re]

def pairedDissipator (s : ℝ) (K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  dissipator K ρ + (Real.exp (-s):ℝ) • dissipator Kᴴ ρ

theorem paired_dissipator_current (s : ℝ) (K : Matrix ι ι ℂ) (p : ι → ℝ) (j : ι) :
    (pairedDissipator s K (diagonalDensity p) j j).re =
      (∑ y, current s (p j) (p y) (Complex.normSq (K j y))) -
      ∑ x, current s (p x) (p j) (Complex.normSq (K x j)) := by
  simp only [pairedDissipator, Matrix.add_apply,Matrix.smul_apply, Complex.add_re,Complex.smul_re,
    dissipator_diag_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
  rw [smul_eq_mul]
  unfold current
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  have h1 : (∑ x, p x*Complex.normSq (K j x)) =
      ∑ x, Complex.normSq (K j x)*p x := by
    apply Finset.sum_congr rfl; intro x _; ring
  have h2 : (∑ x, Real.exp (-s)*(p x*Complex.normSq (K x j))) =
      ∑ x, Complex.normSq (K x j)* (Real.exp (-s)*p x) := by
    apply Finset.sum_congr rfl; intro x _; ring
  have h3 : (∑ x, Real.exp (-s)*(p j*Complex.normSq (K j x))) =
      ∑ x, Complex.normSq (K j x)* (Real.exp (-s)*p j) := by
    apply Finset.sum_congr rfl; intro x _; ring
  have h4 : (∑ x, p j*Complex.normSq (K x j)) =
      ∑ x, Complex.normSq (K x j)*p j := by
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1,h2,h3,h4]
  ring

/-- The entropy trace expression of the literal paired Lindblad dissipator
at a diagonal positive density is the spectral current form exactly. -/
theorem paired_entropy_trace (s : ℝ) (K : Matrix ι ι ℂ) (p : ι → ℝ) (hp : ∀ j, 0 < p j) :
    -(∑ j, (pairedDissipator s K (diagonalDensity p) j j).re * Real.log (p j)) =
      ∑ x, ∑ y, current s (p x) (p y) (Complex.normSq (K x y)) * Real.log (p y/p x) := by
  simp_rw [paired_dissipator_current,Real.log_div (hp _).ne' (hp _).ne',sub_mul,mul_sub,
    Finset.sum_sub_distrib,Finset.sum_mul,neg_sub]
  congr 1
  rw [Finset.sum_comm]

end HeatCeiling

#print axioms HeatCeiling.paired_gain_diagonal
#print axioms HeatCeiling.gram_diag_re
#print axioms HeatCeiling.dissipator_diag_re
#print axioms HeatCeiling.paired_dissipator_current
#print axioms HeatCeiling.paired_entropy_trace

end

/-! Source module: ThermalFeedback -/
noncomputable section
namespace HeatCeiling

def mix (u w : ℝ) : ℝ := (u-w)/(2*u-1)
def m0e (u w : ℝ) : ℝ := (1-mix u w)*u/w
def m1e (u w : ℝ) : ℝ := mix u w*(1-u)/w
def m0g (u w : ℝ) : ℝ := (1-mix u w)*(1-u)/(1-w)
def m1g (u w : ℝ) : ℝ := mix u w*u/(1-w)

theorem feedback_mix {u w : ℝ} (hu : 1/2 < u) (hu1 : u < 1)
    (hw : 1-u ≤ w) (hwu : w ≤ u) :
    0 ≤ mix u w ∧ mix u w ≤ 1 ∧ 0 < w ∧ w < 1 ∧
      (1-mix u w)*u+mix u w*(1-u) = w := by
  unfold mix
  have hd : 0 < 2*u-1 := by linarith
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith),
    by linarith, by linarith, ?_⟩
  have he : (u-w)/(2*u-1)*(2*u-1) = u-w := div_mul_cancel₀ _ hd.ne'
  nlinarith

/-- The four entries are squared diagonal Kraus amplitudes. They are
nonnegative, at most one, and sum to one on each incoming basis state.
The two unnormalized post-measurement diagonal states are exactly the
populations u and 1-u with the stated outcome weights. -/
theorem feedback_diagonal_instrument {u w : ℝ} (hu : 1/2 < u) (hu1 : u < 1)
    (hw : 1-u ≤ w) (hwu : w ≤ u) :
    0 ≤ m0e u w ∧ 0 ≤ m1e u w ∧ m0e u w+m1e u w = 1 ∧
    0 ≤ m0g u w ∧ 0 ≤ m1g u w ∧ m0g u w+m1g u w = 1 ∧
    w*m0e u w=(1-mix u w)*u ∧ (1-w)*m0g u w=(1-mix u w)*(1-u) ∧
    w*m1e u w=mix u w*(1-u) ∧ (1-w)*m1g u w=mix u w*u := by
  obtain ⟨hr,hr1,hw0,hw1,hm⟩ := feedback_mix hu hu1 hw hwu
  have hu0 : 0 ≤ u := by linarith
  have hug : 0 ≤ 1-u := by linarith
  have hwg : 0 < 1-w := by linarith
  have hr0 : 0 ≤ 1-mix u w := by linarith
  have hmg : (1-mix u w)*(1-u)+mix u w*u = 1-w := by nlinarith
  unfold m0e m1e m0g m1g
  refine ⟨by positivity,by positivity,?_,by positivity,by positivity,?_,?_,?_,?_,?_⟩
  · rw [← add_div,hm,div_self hw0.ne']
  · rw [← add_div,hmg,div_self hwg.ne']
  all_goals field_simp

def binaryS (u : ℝ) : ℝ := -u*Real.log u-(1-u)*Real.log (1-u)

theorem binaryS_symmetric (u : ℝ) : binaryS (1-u) = binaryS u := by
  unfold binaryS
  rw [show 1-(1-u)=u by ring]
  ring

theorem binaryS_deriv {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt binaryS (-L u) u := by
  have h0 : u ≠ 0 := hu.ne'
  have h1 : 1-u ≠ 0 := by linarith
  have hf := ((hasDerivAt_id u).neg.mul (Real.hasDerivAt_log h0))
  have hg := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).mul
      ((Real.hasDerivAt_log h1).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)))
  have hm := hf.sub hg
  change HasDerivAt binaryS
    ((-1)*Real.log u + (-u)*u⁻¹ -
      ((0-1)*Real.log (1-u)+(1-u)*((1-u)⁻¹*(0-1)))) u at hm
  convert hm using 1
  unfold L
  rw [Real.log_div h0 h1]
  field_simp; ring

def waitPop (s Γ u t : ℝ) : ℝ := f s+(u-f s)*Real.exp (-Γ*t)
def cycleEntropyDrop (s Γ u t : ℝ) : ℝ := binaryS (waitPop s Γ u t)-binaryS u
def cycleHeat (s Γ u t : ℝ) : ℝ := s*(u-f s)*(1-Real.exp (-Γ*t))

theorem waitPop_zero (s Γ u : ℝ) : waitPop s Γ u 0 = u := by simp [waitPop]

theorem waitPop_deriv_zero (s Γ u : ℝ) :
    HasDerivAt (waitPop s Γ u) (-Γ*(u-f s)) 0 := by
  have hex := (Real.hasDerivAt_exp (-Γ*0)).comp 0 ((hasDerivAt_id 0).const_mul (-Γ))
  have hm := (hex.const_mul (u-f s)).const_add (f s)
  change HasDerivAt (waitPop s Γ u) _ 0 at hm
  convert hm using 1
  simp
  ring

theorem cycle_entropy_deriv {s Γ u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (cycleEntropyDrop s Γ u) (Γ*i s u) 0 := by
  have hb := binaryS_deriv hu hu1
  rw [← waitPop_zero s Γ u] at hb
  have hh := ((hb.comp 0 (waitPop_deriv_zero s Γ u)).sub_const (binaryS u))
  change HasDerivAt (cycleEntropyDrop s Γ u) _ 0 at hh
  convert hh using 1
  unfold i
  rw [waitPop_zero]
  ring

theorem cycle_heat_deriv (s Γ u : ℝ) :
    HasDerivAt (cycleHeat s Γ u) (Γ*q s u) 0 := by
  have hex := (Real.hasDerivAt_exp (-Γ*0)).comp 0 ((hasDerivAt_id 0).const_mul (-Γ))
  have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hex).const_mul (s*(u-f s))
  change HasDerivAt (cycleHeat s Γ u) _ 0 at hh
  convert hh using 1
  simp [q]
  ring

/-- One downward jump joining the two actual population entries 1-u and u
with pair strength Γ/(1+e^{-s}) saturates the specified scalar current. -/
theorem two_population_witness (s Γ u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    weight s (1-u) u (Γ/(1+Real.exp (-s))) = Γ ∧
    s*current s (1-u) u (Γ/(1+Real.exp (-s))) = Γ*q s u ∧
    current s (1-u) u (Γ/(1+Real.exp (-s))) * Real.log (u/(1-u)) = Γ*i s u := by
  have hsum : 1-u+u=1 := by ring
  have hp : pop (1-u) u = u := by rw [pop,hsum,div_one]
  have hden : 0 < 1+Real.exp (-s) := by positivity
  have hw : weight s (1-u) u (Γ/(1+Real.exp (-s))) = Γ := by
    unfold weight
    rw [hsum,mul_one,mul_comm,div_mul_cancel₀ _ hden.ne']
  have hpair := spectral_pair_terms s (1-u) u (Γ/(1+Real.exp (-s)))
    (by linarith) hu
  rw [hw,hp] at hpair
  exact ⟨hw,hpair.1.symm,hpair.2.symm⟩

end HeatCeiling

#print axioms HeatCeiling.feedback_diagonal_instrument
#print axioms HeatCeiling.binaryS_symmetric
#print axioms HeatCeiling.cycle_entropy_deriv
#print axioms HeatCeiling.cycle_heat_deriv
#print axioms HeatCeiling.two_population_witness

end

/-! Source module: TracePolynomial -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Polynomial

namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

def traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap

omit [DecidableEq ι] in
theorem traceCLM_apply (A : Matrix ι ι ℂ) : traceCLM A = A.trace := rfl

theorem hasDerivAt_trace {A : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    {t : ℝ} (h : HasDerivAt A V t) : HasDerivAt (fun s => (A s).trace) V.trace t := by
  exact traceCLM.hasFDerivAt.comp_hasDerivAt t h

/-- Cyclic trace makes the derivative of every noncommutative power collapse
to the usual commutative formula. No spectral simplicity or commutativity of
the velocity is assumed. -/
theorem trace_power_deriv {A : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    {t : ℝ} (h : HasDerivAt A V t) (n : ℕ) :
    HasDerivAt (fun s => ((A s)^n).trace)
      ((n:ℂ)*(((A t)^(n-1))*V).trace) t := by
  have hd := hasDerivAt_trace (h.fun_pow' n)
  convert hd using 1
  rw [Matrix.trace_sum]
  have heq : ∀ j ∈ Finset.range n, (((A t)^(n.pred-j))*V*(A t)^j).trace =
      (((A t)^(n-1))*V).trace := by
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have hle : j ≤ n.pred := by rw [Nat.pred_eq_sub_one]; omega
    have he : j+(n.pred-j) = n-1 := by rw [Nat.pred_eq_sub_one]; omega
    rw [Matrix.trace_mul_cycle, ← pow_add,he]
  rw [Finset.sum_congr rfl heq]
  simp

/-- Exact differential of the trace of a real-coefficient matrix polynomial.
The path is arbitrary real differentiable through complex matrices. -/
theorem trace_polynomial_deriv {A : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    {t : ℝ} (h : HasDerivAt A V t) (P : ℝ[X]) :
    HasDerivAt (fun s => (Polynomial.aeval (A s) P).trace)
      ((Polynomial.aeval (A t) P.derivative)*V).trace t := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    · ext s
      simp
    · simp [add_mul]
  | monomial n c =>
    have hd := (trace_power_deriv h n).const_smul c
    simp only [Polynomial.aeval_monomial,Polynomial.derivative_monomial]
    simp only [Algebra.algebraMap_eq_smul_one', smul_mul_assoc, one_mul, Matrix.trace_smul]
    convert hd using 1
    simp [Complex.real_smul, Complex.ofReal_mul, mul_assoc]

end HeatCeiling

#print axioms HeatCeiling.trace_power_deriv
#print axioms HeatCeiling.trace_polynomial_deriv

end

/-! Source module: TraceC1Approx -/
noncomputable section
open Set
open scoped Polynomial

namespace HeatCeiling

theorem polynomial_primitive (P : ℝ[X]) : ∃ Q : ℝ[X], Q.derivative = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨p,hp⟩ := hP
    obtain ⟨q,hq⟩ := hQ
    exact ⟨p+q, by rw [Polynomial.derivative_add,hp,hq]⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n+1) (c/(n+1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    norm_num
    congr 1
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp

/-- Both the values and the derivatives of a C¹ real function on a closed
interval admit simultaneous approximation by a single polynomial. -/
theorem exists_C1_polynomial {a b eps : ℝ} (hab : a ≤ b) (heps : 0 < eps)
    (f g : ℝ → ℝ) (hfg : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    ∃ P : ℝ[X], ∀ x ∈ Icc a b, |P.eval x-f x| ≤ eps ∧
      |P.derivative.eval x-g x| ≤ eps := by
  let δ := eps/(b-a+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn a b g hg δ hδ
  obtain ⟨R,hR⟩ := polynomial_primitive Q
  let P := R+Polynomial.C (f a-R.eval a)
  have hP : P.derivative = Q := by simp [P,hR]
  have hp0 : P.eval a = f a := by simp [P]
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hδle : δ ≤ eps := by
    unfold δ
    apply (div_le_iff₀ (by linarith : 0 < b-a+1)).2
    nlinarith
  refine ⟨P, ?_⟩
  intro x hx
  constructor
  · let F := fun y => P.eval y-f y
    have hder : ∀ y ∈ Icc a b, HasDerivWithinAt F (Q.eval y-g y) (Icc a b) y := by
      intro y hy
      have hD := (P.hasDerivAt y).sub (hfg y hy)
      rw [hP] at hD
      exact hD.hasDerivWithinAt
    have hbound : ∀ y ∈ Icc a b, ‖Q.eval y-g y‖ ≤ δ := by
      intro y hy
      exact (hQ y hy).le
    have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound ha hx
    have hFa : F a = 0 := by dsimp [F]; rw [hp0,sub_self]
    rw [hFa,sub_zero] at hm
    have hxa : 0 ≤ x-a := sub_nonneg.mpr hx.1
    simp only [Real.norm_eq_abs,abs_of_nonneg hxa] at hm
    change |P.eval x-f x| ≤ δ*(x-a) at hm
    apply hm.trans
    have hδEq : δ*(b-a+1)=eps := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by linarith)
    nlinarith [mul_nonneg hδ.le (show 0 ≤ b-x by linarith [hx.2])]
  · rw [hP]
    exact (hQ x hx).le.trans hδle

end HeatCeiling

#print axioms HeatCeiling.polynomial_primitive
#print axioms HeatCeiling.exists_C1_polynomial

end

/-! Source module: TraceCFCDerivative -/
noncomputable section
open Set Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

theorem cfc_poly_error (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) (P : ℝ[X]) {a b e : ℝ} (he : 0 ≤ e)
    (hspec : spectrum ℝ A ⊆ Icc a b)
    (hf : ContinuousOn f (Icc a b))
    (herr : ∀ x ∈ Icc a b, |P.eval x-f x| ≤ e) :
    ‖Polynomial.aeval A P - cfc f A‖ ≤ e := by
  rw [← cfc_polynomial P A hA.isSelfAdjoint,
    ← cfc_sub P.eval f A P.continuousOn (hf.mono hspec)]
  apply norm_cfc_le he
  intro x hx
  exact herr x (hspec hx)

private theorem uniform_bound_to_limit {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → ℝ → E) (f : ℝ → E) (U : Set ℝ) (C : ℝ)
    (h : ∀ n t, t ∈ U → ‖F n t-f t‖ ≤ C*(1/((n:ℝ)+1))) :
    TendstoUniformlyOn F f atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  have hlim : Tendsto (fun n : ℕ => C*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [(tendsto_order.1 hlim).2 eps heps] with n hn
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (h n t ht).trans_lt hn

/-- A real differentiable Hermitian matrix path with common compact spectral
interval and uniformly bounded velocity has the actual trace-CFC derivative.
The polynomial approximants are constructed and converged, not hypotheses. -/
theorem trace_cfc_derivative (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (hU : IsOpen U) {a b M t : ℝ} (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (_hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (f g : ℝ → ℝ) (hfg : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun z => (cfc f (A z)).trace) ((cfc g (A t))*V t).trace t := by
  classical
  have hf : ContinuousOn f (Icc a b) := fun x hx =>
    (hfg x hx).continuousAt.continuousWithinAt
  have hex : ∀ n : ℕ, ∃ P : ℝ[X], ∀ x ∈ Icc a b,
      |P.eval x-f x| ≤ 1/((n:ℝ)+1) ∧ |P.derivative.eval x-g x| ≤ 1/((n:ℝ)+1) :=
    fun n => exists_C1_polynomial hab (by positivity) f g hfg hg
  choose P hP using hex
  let FC := fun n z => (Polynomial.aeval (A z) (P n)).trace
  let GC := fun n z => ((Polynomial.aeval (A z) (P n).derivative)*V z).trace
  let F := fun z => (cfc f (A z)).trace
  let G := fun z => ((cfc g (A z))*V z).trace
  have hval : ∀ n z, z ∈ U → ‖FC n z-F z‖ ≤ ‖(traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ)‖*(1/((n:ℝ)+1)) := by
    intro n z hz
    let T : Matrix ι ι ℂ →L[ℝ] ℂ := traceCLM
    have he := cfc_poly_error (A z) (hA z hz) f (P n) (by positivity)
      (hspec z hz) hf (fun x hx => (hP n x hx).1)
    change ‖T (Polynomial.aeval (A z) (P n)) - T (cfc f (A z))‖ ≤ _
    rw [← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg T))
  have hder : ∀ n z, z ∈ U → ‖GC n z-G z‖ ≤
      (‖(traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ)‖*M)*(1/((n:ℝ)+1)) := by
    intro n z hz
    let T : Matrix ι ι ℂ →L[ℝ] ℂ := traceCLM
    have he := cfc_poly_error (A z) (hA z hz) g (P n).derivative (by positivity)
      (hspec z hz) hg (fun x hx => (hP n x hx).2)
    change ‖T ((Polynomial.aeval (A z) (P n).derivative)*V z)-
      T ((cfc g (A z))*V z)‖ ≤ _
    rw [← map_sub,← sub_mul]
    calc
      _ ≤ ‖T‖*‖(Polynomial.aeval (A z) (P n).derivative-cfc g (A z))*V z‖ :=
        T.le_opNorm _
      _ ≤ ‖T‖*(‖Polynomial.aeval (A z) (P n).derivative-cfc g (A z)‖*‖V z‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg T)
      _ ≤ ‖T‖*((1/((n:ℝ)+1))*M) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul he (hV z hz) (norm_nonneg _) (by positivity)) (norm_nonneg T)
      _ = _ := by change ‖T‖ * ((1/((n:ℝ)+1))*M) = ‖T‖*M*(1/((n:ℝ)+1)); ring 
  have hfun := uniform_bound_to_limit FC F U _ hval
  have hdfun := uniform_bound_to_limit GC G U _ hder
  have hh : ∀ n z, z ∈ U → HasDerivAt (FC n) (GC n z) z := by
    intro n z hz
    exact trace_polynomial_deriv (hAV z hz) (P n)
  exact hasDerivAt_of_tendstoUniformlyOn hU hdfun (Filter.Eventually.of_forall hh)
    (fun z hz => hfun.tendsto_at hz) ht

theorem entropyTrace_deriv (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (hU : IsOpen U) {a b M t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M) :
    HasDerivAt (fun z => (cfc (fun x => -x*Real.log x) (A z)).trace)
      ((cfc (fun x => -Real.log x-1) (A t))*V t).trace t := by
  apply trace_cfc_derivative A V U hU hab ht hA hspec hAV hM hV
  · intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hh := (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx0.ne')
    change HasDerivAt (fun x => -x*Real.log x) (-1*Real.log x+(-x)*x⁻¹) x at hh
    convert hh using 1
    field_simp; ring
  · intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    exact ((Real.hasDerivAt_log hx0.ne').neg.sub_const 1).continuousAt.continuousWithinAt

end HeatCeiling

#print axioms HeatCeiling.cfc_poly_error
#print axioms HeatCeiling.trace_cfc_derivative
#print axioms HeatCeiling.entropyTrace_deriv

end

/-! Source module: EntropyTracePhysical -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

/-- The trace-entropy functional is literally the eigenvalue entropy, including
degenerate spectra. -/
theorem cfc_trace_eq_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i):ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,one_mul, Matrix.trace_diagonal]
  rfl

/-- Trace against a function of a Hermitian matrix is exactly the weighted
diagonal of the second matrix in the Hermitian eigenbasis. -/
theorem cfc_trace_mul_eigenbasis (A V : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((cfc f A)*V).trace =
      ∑ j, (f (hA.eigenvalues j):ℂ)*
       (((star hA.eigenvectorUnitary : Matrix ι ι ℂ)*V*(hA.eigenvectorUnitary : Matrix ι ι ℂ)) j j) := by
  rw [hA.cfc_eq f,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace]
  simp [Matrix.mul_diagonal,mul_comm]

omit [DecidableEq ι] in
/-- The scalar exponential partner in the user's stated physical Lindblad
model induces the exact rate multiplier, not a free coefficient. -/
theorem dissipator_complex_real_scale (K ρ : Matrix ι ι ℂ) (r : ℂ) (hr : star r = r) :
    dissipator (r • K) ρ = (r*r) • dissipator K ρ := by
  unfold dissipator
  rw [Matrix.conjTranspose_smul,hr]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,smul_add]
  rw [mul_comm (1/2:ℂ) (r*r)]

omit [DecidableEq ι] in
theorem literal_thermal_partner (s : ℝ) (K ρ : Matrix ι ι ℂ) :
    dissipator K ρ + dissipator ((Real.exp (-s/2):ℝ) • Kᴴ) ρ =
      pairedDissipator s K ρ := by
  have hr : star ((Real.exp (-s/2):ℝ):ℂ) = ((Real.exp (-s/2):ℝ):ℂ) := by
    exact Complex.conj_ofReal _
  change dissipator K ρ + dissipator ((↑(Real.exp (-s/2)):ℂ) • Kᴴ) ρ = _
  rw [dissipator_complex_real_scale _ _ _ hr]
  unfold pairedDissipator
  rw [← Complex.ofReal_mul,← Real.exp_add,
    show -s/2 + -s/2 = -s by ring]
  rfl

/-- Exact entropy derivative with the trace-preservation term removed. The
functional is actual spectral von Neumann entropy by cfc_trace_eq_spectral. -/
theorem entropyTrace_deriv_tracezero (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (hU : IsOpen U) {a b M t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : (V t).trace = 0) :
    HasDerivAt (fun z => (cfc (fun x => -x*Real.log x) (A z)).trace)
      (-((cfc Real.log (A t))*V t).trace) t := by
  have hd := entropyTrace_deriv A V U hU ha hab ht hA hspec hAV hM hV
  have hlog : ContinuousOn Real.log (spectrum ℝ (A t)) := by
    intro x hx
    exact (Real.continuousAt_log (ne_of_gt (ha.trans_le (hspec t ht hx).1))).continuousWithinAt
  have hneg := hlog.neg
  rw [cfc_sub (fun x => -Real.log x) (fun _ : ℝ => (1:ℝ)) (A t) hneg continuousOn_const,
      cfc_neg Real.log (A t), cfc_const_one ℝ (A t) (hA t ht).isSelfAdjoint] at hd
  simp only [sub_mul,neg_mul,one_mul,Matrix.trace_sub,Matrix.trace_neg,htr,sub_zero] at hd
  simpa only [neg_mul] using hd

omit [DecidableEq ι] in
theorem dissipator_trace_zero (K ρ : Matrix ι ι ℂ) :
    (dissipator K ρ).trace = 0 := by
  unfold dissipator
  simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add]
  rw [Matrix.trace_mul_cycle K ρ Kᴴ, Matrix.trace_mul_comm ρ (Kᴴ*K)]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem paired_dissipator_trace_zero (s : ℝ) (K ρ : Matrix ι ι ℂ) :
    (pairedDissipator s K ρ).trace = 0 := by
  simp [pairedDissipator,Matrix.trace_add,Matrix.trace_smul,dissipator_trace_zero]

/-- Hamiltonian commutators make no entropy contribution, as an actual
matrix functional calculus / trace identity. -/
theorem hamiltonian_entropy_zero (A H : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ((cfc Real.log A)*(H*A-A*H)).trace = 0 := by
  have hc := cfc_commute_cfc Real.log id A
  rw [cfc_id ℝ A hA.isSelfAdjoint] at hc
  rw [mul_sub,Matrix.trace_sub,← mul_assoc, Matrix.trace_mul_cycle,
    ← hc.eq, mul_assoc]
  exact sub_self _

end HeatCeiling

#print axioms HeatCeiling.cfc_trace_eq_spectral
#print axioms HeatCeiling.cfc_trace_mul_eigenbasis
#print axioms HeatCeiling.dissipator_complex_real_scale
#print axioms HeatCeiling.literal_thermal_partner
#print axioms HeatCeiling.entropyTrace_deriv_tracezero
#print axioms HeatCeiling.dissipator_trace_zero
#print axioms HeatCeiling.paired_dissipator_trace_zero
#print axioms HeatCeiling.hamiltonian_entropy_zero

end

/-! Source module: PhysicalThermalSupport -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace HeatCeiling
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

def basisMap (U : unitary (Matrix ι ι ℂ)) :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ (star U)

theorem basisMap_apply (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    basisMap U X = (star U : Matrix ι ι ℂ)*X*(U : Matrix ι ι ℂ) := by
  rw [basisMap,Unitary.conjStarAlgAut_star_apply]

theorem basisMap_trace (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (basisMap U X).trace = X.trace := by
  rw [basisMap_apply,Matrix.trace_mul_cycle]
  change ((U : Matrix ι ι ℂ)*(↑(star U):Matrix ι ι ℂ)*X).trace = X.trace
  rw [Unitary.coe_mul_star_self,one_mul]

theorem basisMap_norm (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ‖basisMap U X‖ = ‖X‖ := by
  rw [basisMap_apply,CStarRing.norm_mul_coe_unitary]
  change ‖(↑(star U):Matrix ι ι ℂ)*X‖ = ‖X‖
  exact CStarRing.norm_coe_unitary_mul (star U) X

theorem basisMap_conjTranspose (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    basisMap U Xᴴ = (basisMap U X)ᴴ :=
  map_star (basisMap U) X

theorem basisMap_dissipator (U : unitary (Matrix ι ι ℂ)) (K ρ : Matrix ι ι ℂ) :
    basisMap U (dissipator K ρ) =
      dissipator (basisMap U K) (basisMap U ρ) := by
  unfold dissipator
  simp only [map_sub,map_add,map_mul,map_smul,basisMap_conjTranspose]

theorem basisMap_paired (U : unitary (Matrix ι ι ℂ)) (s : ℝ) (K ρ : Matrix ι ι ℂ) :
    basisMap U (pairedDissipator s K ρ) =
      pairedDissipator s (basisMap U K) (basisMap U ρ) := by
  unfold pairedDissipator
  change basisMap U (dissipator K ρ + (↑(Real.exp (-s)):ℂ) • dissipator Kᴴ ρ)
    = dissipator (basisMap U K) (basisMap U ρ) +
      (↑(Real.exp (-s)):ℂ) • dissipator (basisMap U K)ᴴ (basisMap U ρ)
  simp only [map_add,map_smul,basisMap_dissipator,basisMap_conjTranspose]

theorem eigenbasis_density (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    basisMap hA.eigenvectorUnitary A = diagonalDensity hA.eigenvalues := by
  have h := hA.spectral_theorem
  change A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (diagonalDensity hA.eigenvalues) at h
  unfold basisMap
  rw [← Unitary.conjStarAlgAut_symm]
  exact (congrArg (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary).symm h).trans
    (StarAlgEquiv.symm_apply_apply _ _)

theorem budget_basis (U : unitary (Matrix ι ι ℂ)) (s : κ → ℝ)
    (K : κ → Matrix ι ι ℂ) :
    bathBudgetMatrix s (fun k => basisMap U (K k)) =
      basisMap U (bathBudgetMatrix s K) := by
  unfold bathBudgetMatrix
  simp only [map_sum,map_add,map_mul,map_smul,basisMap_conjTranspose]

def pairHeat (s : ℝ) (K ρ : Matrix ι ι ℂ) : ℝ :=
  s*((ρ*(Kᴴ*K)).trace.re-Real.exp (-s)*(ρ*(K*Kᴴ)).trace.re)

def heatRate (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : ℝ :=
  ∑ k, pairHeat (s k) (K k) ρ

def bathVelocity (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, pairedDissipator (s k) (K k) ρ

def physicalVelocity (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • (H*ρ-ρ*H) +
  ∑ k, (dissipator (K k) ρ +
    dissipator ((Real.exp (-s k/2):ℝ) • (K k)ᴴ) ρ)

omit [DecidableEq ι] in
theorem physicalVelocity_paired (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H ρ : Matrix ι ι ℂ) :
    physicalVelocity s K H ρ =
      (-Complex.I) • (H*ρ-ρ*H) + bathVelocity s K ρ := by
  simp [physicalVelocity,bathVelocity,literal_thermal_partner]

omit [DecidableEq ι] in
theorem physicalVelocity_trace_zero (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H ρ : Matrix ι ι ℂ) :
    (physicalVelocity s K H ρ).trace = 0 := by
  rw [physicalVelocity_paired]
  simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_sum,
    bathVelocity,paired_dissipator_trace_zero,Finset.sum_const_zero]
  rw [Matrix.trace_mul_comm H ρ,sub_self,smul_zero,zero_add]

theorem pairHeat_basis (U : unitary (Matrix ι ι ℂ)) (s : ℝ) (K ρ : Matrix ι ι ℂ) :
    pairHeat s K ρ = pairHeat s (basisMap U K) (basisMap U ρ) := by
  unfold pairHeat
  rw [← basisMap_conjTranspose, ← map_mul, ← map_mul, ← map_mul,← map_mul,
    basisMap_trace,basisMap_trace]

theorem trace_density_mul (p : ι → ℝ) (X : Matrix ι ι ℂ) :
    ((diagonalDensity p)*X).trace.re = ∑ j, p j*(X j j).re := by
  unfold diagonalDensity Matrix.trace
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,Complex.re_sum,Complex.re_ofReal_mul]

theorem pairHeat_diagonal (s : ℝ) (K : Matrix ι ι ℂ) (p : ι → ℝ) :
    pairHeat s K (diagonalDensity p) =
      ∑ x,∑ y,s*current s (p x) (p y) (Complex.normSq (K x y)) := by
  unfold pairHeat
  rw [trace_density_mul,trace_density_mul]
  simp_rw [gram_diag_re]
  have hrow (x : ι) : ((K*Kᴴ) x x).re = ∑ y, Complex.normSq (K x y) := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply,Complex.mul_conj,Complex.re_sum]
  simp_rw [hrow,Finset.mul_sum]
  have he : (∑ x, ∑ y, p x*Complex.normSq (K y x)) =
      ∑ y, ∑ x, p x*Complex.normSq (K y x) := Finset.sum_comm
  rw [he]
  unfold current
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  · apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring

def eigJump (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (K : κ → Matrix ι ι ℂ) :
  κ → Matrix ι ι ℂ := fun k => basisMap hA.eigenvectorUnitary (K k)

theorem actual_heat_eq_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) :
    heatRate s K A = spectralHeat s (eigJump A hA K) hA.eigenvalues := by
  unfold heatRate spectralHeat eigJump
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [pairHeat_basis hA.eigenvectorUnitary,eigenbasis_density A hA,pairHeat_diagonal]

theorem actual_entropy_pair_eq_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : ℝ) (K : Matrix ι ι ℂ) (hp : ∀ j, 0 < hA.eigenvalues j) :
    -((cfc Real.log A)*pairedDissipator s K A).trace.re =
      ∑ x,∑ y,current s (hA.eigenvalues x) (hA.eigenvalues y)
        (Complex.normSq ((basisMap hA.eigenvectorUnitary K) x y)) *
        Real.log (hA.eigenvalues y/hA.eigenvalues x) := by
  rw [cfc_trace_mul_eigenbasis A (pairedDissipator s K A) hA Real.log]
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  have he : ∀ j,
      (((star hA.eigenvectorUnitary : Matrix ι ι ℂ)*pairedDissipator s K A*
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j j).re =
      (pairedDissipator s (basisMap hA.eigenvectorUnitary K)
        (diagonalDensity hA.eigenvalues) j j).re := by
    intro j
    rw [← basisMap_apply,basisMap_paired,eigenbasis_density A hA]
  simp_rw [he]
  rw [← paired_entropy_trace s (basisMap hA.eigenvectorUnitary K) hA.eigenvalues hp]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_entropy_velocity_eq_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (hp : ∀ j, 0 < hA.eigenvalues j) :
    -((cfc Real.log A)*physicalVelocity s K H A).trace.re =
      spectralEntropy s (eigJump A hA K) hA.eigenvalues := by
  rw [physicalVelocity_paired]
  simp only [mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,
    hamiltonian_entropy_zero A H hA,smul_zero,zero_add,bathVelocity,Matrix.mul_sum,
    Matrix.trace_sum,Complex.re_sum,← Finset.sum_neg_distrib,actual_entropy_pair_eq_spectral A hA _ _ hp]
  simp [spectralEntropy,eigJump,Fintype.sum_prod_type]

def densityEntropy (A : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x => -x*Real.log x) A).trace.re

/-- Actual instantaneous thermal-ceiling endpoint: the state is an arbitrary
finite positive-density path, the velocity is the literal Lindblad generator
with Hamiltonian. There is no assumed scalar entropy derivative, no assumed
spectral current reduction and no assumed coupling budget. Neutral noise is
explicitly absent. -/
theorem physical_instantaneous_support (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (hU : IsOpen U) {a b M t Y u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : (A t).trace = 1)
    (hVel : V t = physicalVelocity s K H (A t))
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ J : ℝ, HasDerivAt (fun z => densityEntropy (A z)) J t ∧
      heatRate s K (A t) - (Y/D (f Y) u)*J
        ≤ ‖bathBudgetMatrix s K‖*h Y u (Y/D (f Y) u) := by
  let hAt := hA t ht
  let p := hAt.eigenvalues
  have hp : ∀ j, 0 < p j := by
    intro j
    have hm : p j ∈ spectrum ℝ (A t) := by
      rw [hAt.spectrum_real_eq_range_eigenvalues]
      exact ⟨j,rfl⟩
    exact ha.trans_le (hspec t ht hm).1
  have hpsum : ∑ j,p j = 1 := by
    have htC := cfc_trace_eq_spectral (A t) hAt (id : ℝ → ℝ)
    rw [cfc_id ℝ (A t) hAt.isSelfAdjoint,htr] at htC
    have hr := congrArg Complex.re htC
    simpa [p,Complex.re_sum] using hr.symm
  have hVtr : (V t).trace = 0 := by
    rw [hVel,physicalVelocity_trace_zero]
  have hder := entropyTrace_deriv_tracezero A V U hU ha hab ht hA hspec hAV hM hV hVtr
  let J := -((cfc Real.log (A t))*V t).trace.re
  refine ⟨J, ?_, ?_⟩
  · have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
    simpa only [densityEntropy,J,Complex.reCLM_apply,Function.comp_def,Complex.neg_re] using hh
  have hJ : J = spectralEntropy s (eigJump (A t) hAt K) p := by
    dsimp [J]
    rw [hVel,actual_entropy_velocity_eq_spectral (A t) hAt s K H hp]
  rw [hJ,actual_heat_eq_spectral (A t) hAt]
  have hh := matrix_spectral_ceiling s (eigJump (A t) hAt K) p hY hu hd hp hpsum hs hsY
  unfold eigJump at hh
  rw [budget_basis hAt.eigenvectorUnitary,basisMap_norm] at hh
  exact hh

end HeatCeiling

#print axioms HeatCeiling.basisMap_trace
#print axioms HeatCeiling.basisMap_norm
#print axioms HeatCeiling.basisMap_dissipator
#print axioms HeatCeiling.basisMap_paired
#print axioms HeatCeiling.eigenbasis_density
#print axioms HeatCeiling.budget_basis
#print axioms HeatCeiling.physicalVelocity_paired
#print axioms HeatCeiling.physicalVelocity_trace_zero
#print axioms HeatCeiling.pairHeat_basis
#print axioms HeatCeiling.trace_density_mul
#print axioms HeatCeiling.pairHeat_diagonal
#print axioms HeatCeiling.actual_heat_eq_spectral
#print axioms HeatCeiling.actual_entropy_pair_eq_spectral
#print axioms HeatCeiling.actual_entropy_velocity_eq_spectral
#print axioms HeatCeiling.physical_instantaneous_support

end

/-! Source module: NeutralUnitalSupport -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

def neutralVelocity (L : ν → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, dissipator (L k) ρ

def unitalBalance (L : ν → Matrix ι ι ℂ) : Prop :=
  (∑ k, L k * (L k)ᴴ) = ∑ k, (L k)ᴴ * L k

omit [DecidableEq ι] in
theorem neutral_trace_zero (L : ν → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (neutralVelocity L ρ).trace = 0 := by
  simp [neutralVelocity,Matrix.trace_sum,dissipator_trace_zero]

theorem neutral_basis (U : unitary (Matrix ι ι ℂ)) (L : ν → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    basisMap U (neutralVelocity L ρ) =
      neutralVelocity (fun k => basisMap U (L k)) (basisMap U ρ) := by
  simp [neutralVelocity,map_sum,basisMap_dissipator]

theorem unital_basis (U : unitary (Matrix ι ι ℂ)) (L : ν → Matrix ι ι ℂ) (h : unitalBalance L) :
    unitalBalance (fun k => basisMap U (L k)) := by
  unfold unitalBalance at h ⊢
  simpa only [map_sum,map_mul,basisMap_conjTranspose] using congrArg (basisMap U) h

theorem dissipator_entropy_diagonal (K : Matrix ι ι ℂ) (p : ι → ℝ) (hp : ∀ j, 0 < p j) :
    -(∑ j, (dissipator K (diagonalDensity p) j j).re*Real.log (p j)) =
      ∑ x,∑ y, Complex.normSq (K x y)*p y*Real.log (p y/p x) := by
  simp_rw [dissipator_diag_re,Real.log_div (hp _).ne' (hp _).ne',mul_sub,sub_mul,
    Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,neg_sub]
  have h1 : (∑ j, ∑ y, p j*Complex.normSq (K y j)*Real.log (p j)) =
      ∑ x, ∑ y, Complex.normSq (K x y)*p y*Real.log (p y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  have h2 : (∑ j, ∑ y, p y*Complex.normSq (K j y)*Real.log (p j)) =
      ∑ x, ∑ y, Complex.normSq (K x y)*p y*Real.log (p x) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [h1,h2]

theorem log_ratio_current_lower {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    w*(b-a) ≤ w*b*Real.log (b/a) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ w*b by positivity)
  have hbeq : w*b*(a/b-1)=w*a-w*b := by field_simp
  rw [hbeq] at hm
  rw [Real.log_div hb.ne' ha.ne']
  nlinarith

omit [DecidableEq ι] in
theorem unital_balance_diagonal (L : ν → Matrix ι ι ℂ) (h : unitalBalance L) (j : ι) :
    (∑ k, ∑ y, Complex.normSq (L k y j)) =
      ∑ k, ∑ x, Complex.normSq (L k j x) := by
  unfold unitalBalance at h
  have hh := congrArg (fun X : Matrix ι ι ℂ => (X j j).re) h
  simp only [Matrix.sum_apply,Complex.re_sum,gram_diag_re] at hh
  have hr (k : ν) : ((L k*(L k)ᴴ) j j).re = ∑ x, Complex.normSq (L k j x) := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply,Complex.mul_conj,Complex.re_sum]
  simp_rw [hr] at hh
  exact hh.symm

omit [DecidableEq ι] in
theorem unital_linear_obstruction_zero (L : ν → Matrix ι ι ℂ) (h : unitalBalance L) (p : ι → ℝ) :
    ∑ k,∑ x,∑ y, Complex.normSq (L k x y)*(p y-p x) = 0 := by
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have h1 : (∑ k,∑ x,∑ y,Complex.normSq (L k x y)*p y) =
      ∑ y,p y*(∑ k,∑ x,Complex.normSq (L k x y)) := by
    calc
      _ = ∑ k,∑ y,∑ x,Complex.normSq (L k x y)*p y := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm]
      _ = ∑ y,∑ k,∑ x,Complex.normSq (L k x y)*p y := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum,mul_comm]
  have h2 : (∑ k,∑ x,∑ y,Complex.normSq (L k x y)*p x) =
      ∑ x,p x*(∑ k,∑ y,Complex.normSq (L k x y)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum,mul_comm]
  rw [h1,h2]
  simp_rw [unital_balance_diagonal L h]
  exact sub_self _

theorem neutral_entropy_diagonal_nonneg (L : ν → Matrix ι ι ℂ) (h : unitalBalance L)
    (p : ι → ℝ) (hp : ∀ j, 0 < p j) :
    0 ≤ -(∑ j, (neutralVelocity L (diagonalDensity p) j j).re*Real.log (p j)) := by
  unfold neutralVelocity
  simp only [Matrix.sum_apply,Complex.re_sum,Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  simp_rw [dissipator_entropy_diagonal _ _ hp]
  calc
    0 = ∑ k, ∑ x, ∑ y,Complex.normSq (L k x y)*(p y-p x) :=
      (unital_linear_obstruction_zero L h p).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      exact log_ratio_current_lower (hp x) (hp y) (Complex.normSq_nonneg _)

theorem actual_neutral_entropy_nonneg (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hp : ∀ j, 0 < hA.eigenvalues j) :
    0 ≤ -((cfc Real.log A)*neutralVelocity L A).trace.re := by
  rw [cfc_trace_mul_eigenbasis A (neutralVelocity L A) hA Real.log]
  simp only [Complex.re_sum,Complex.re_ofReal_mul]
  have he : ∀ j,
      (((star hA.eigenvectorUnitary : Matrix ι ι ℂ)*neutralVelocity L A*
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j j).re =
      (neutralVelocity (fun k => basisMap hA.eigenvectorUnitary (L k))
        (diagonalDensity hA.eigenvalues) j j).re := by
    intro j
    rw [← basisMap_apply,neutral_basis,eigenbasis_density A hA]
  simp_rw [he]
  convert neutral_entropy_diagonal_nonneg _ (unital_basis hA.eigenvectorUnitary L hL) _ hp using 1
  congr 1
  apply Finset.sum_congr rfl; intro j _
  ring

theorem physical_instantaneous_support_unital (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t Y u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : (A t).trace = 1)
    (hVel : V t = physicalVelocity s K H (A t) + neutralVelocity L (A t))
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ J : ℝ, HasDerivAt (fun z => densityEntropy (A z)) J t ∧
      heatRate s K (A t) - (Y/D (f Y) u)*J
        ≤ ‖bathBudgetMatrix s K‖*h Y u (Y/D (f Y) u) := by
  let hAt := hA t ht
  let p := hAt.eigenvalues
  have hp : ∀ j, 0 < p j := by
    intro j
    have hm : p j ∈ spectrum ℝ (A t) := by
      rw [hAt.spectrum_real_eq_range_eigenvalues]
      exact ⟨j,rfl⟩
    exact ha.trans_le (hspec t ht hm).1
  have hpsum : ∑ j,p j = 1 := by
    have htC := cfc_trace_eq_spectral (A t) hAt (id : ℝ → ℝ)
    rw [cfc_id ℝ (A t) hAt.isSelfAdjoint,htr] at htC
    have hr := congrArg Complex.re htC
    simpa [p,Complex.re_sum] using hr.symm
  have hVtr : (V t).trace = 0 := by
    rw [hVel,Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  have hder := entropyTrace_deriv_tracezero A V U hU ha hab ht hA hspec hAV hM hV hVtr
  let J := -((cfc Real.log (A t))*V t).trace.re
  refine ⟨J, ?_, ?_⟩
  · have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
    simpa only [densityEntropy,J,Complex.reCLM_apply,Function.comp_def,Complex.neg_re] using hh
  have hJ : spectralEntropy s (eigJump (A t) hAt K) p ≤ J := by
    dsimp [J]
    rw [hVel,mul_add,Matrix.trace_add,Complex.add_re,neg_add]
    rw [actual_entropy_velocity_eq_spectral (A t) hAt s K H hp]
    linarith [actual_neutral_entropy_nonneg (A t) hAt L hL hp]
  rw [actual_heat_eq_spectral (A t) hAt]
  have hh := matrix_spectral_ceiling s (eigJump (A t) hAt K) p hY hu hd hp hpsum hs hsY
  unfold eigJump at hh
  rw [budget_basis hAt.eigenvectorUnitary,basisMap_norm] at hh
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hJ (div_nonneg hY.le hd.le)) _).trans hh

end HeatCeiling

#print axioms HeatCeiling.actual_neutral_entropy_nonneg
#print axioms HeatCeiling.physical_instantaneous_support_unital

end

/-! Source module: ThermalFrontierCompletion -/
noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace HeatCeiling

theorem f_lt_half {Y : ℝ} (hY : 0 < Y) : f Y < 1/2 := by
  unfold f
  apply one_div_lt_one_div_of_lt (by norm_num)
  have he : 1 < Real.exp Y := by simpa using Real.exp_lt_exp.mpr hY
  linarith

theorem i_half (Y : ℝ) : i Y (1/2) = 0 := by norm_num [i,L]

theorem D_at_f_neg {Y : ℝ} (hY : 0 < Y) : D (f Y) (f Y) < 0 := by
  have hf := f_pos Y
  have hf1 : 0 < 1-f Y := by linarith [f_lt_half hY]
  unfold D
  rw [sub_self,zero_div,add_zero]
  exact sub_neg.mpr (Real.log_lt_log hf (by linarith [f_lt_half hY]))

theorem D_strictMono {Y : ℝ} (hY : 0 < Y) :
    StrictMonoOn (D (f Y)) (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun u hu => (D_deriv (f Y) u hu.1 hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(D_deriv (f Y) u hu.1 hu.2).deriv]
    exact D2_pos hY.le hu.1 hu.2

theorem minimizer_exists {Y : ℝ} (hY : 0 < Y) :
    ∃ u, u ∈ Ioo (f Y) (1/2) ∧ D (f Y) u = 0 := by
  have hf := f_pos Y
  have hf2 := f_lt_half hY
  have hct : ContinuousOn (D (f Y)) (Icc (f Y) (1/2)) := by
    intro x hx
    exact (D_deriv (f Y) x (hf.trans_le hx.1) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hz : (0:ℝ) ∈ Icc (D (f Y) (f Y)) (D (f Y) (1/2)) :=
    ⟨(D_at_f_neg hY).le,(D_half hY).2.le⟩
  obtain ⟨u,hu,hd⟩ := intermediate_value_Icc hf2.le hct hz
  have hul : f Y < u := lt_of_le_of_ne hu.1 fun he => by
    rw [← he] at hd
    exact (D_at_f_neg hY).ne hd
  have hur : u < 1/2 := lt_of_le_of_ne hu.2 fun he => by
    rw [he] at hd
    exact (D_half hY).2.ne' hd
  exact ⟨u,⟨hul,hur⟩,hd⟩

theorem i_minimum {Y m u : ℝ} (hY : 0 < Y) (hm : m ∈ Ioo (f Y) (1/2))
    (hd : D (f Y) m = 0) (hu : u ∈ Ioo (0:ℝ) 1) :
    i Y m ≤ i Y u := by
  have hm' : m ∈ Ioo (0:ℝ) 1 := ⟨(f_pos Y).trans hm.1, by linarith [hm.2]⟩
  simpa [hd] using i_tangent hY.le hm' hu

theorem i_minimum_neg {Y m : ℝ} (_hY : 0 < Y) (hm : m ∈ Ioo (f Y) (1/2)) :
    i Y m < 0 := by
  have hm0 : 0 < m := (f_pos Y).trans hm.1
  have hm1 : 0 < 1-m := by linarith [hm.2]
  have hL : L m < 0 := by
    unfold L
    exact Real.log_neg (div_pos hm0 hm1) ((div_lt_one hm1).2 (by linarith [hm.2]))
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hm.1) hL

theorem every_i_above_minimum {Y m s v : ℝ} (hY : 0 < Y)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0)
    (hs : 0 ≤ s) (hsY : s ≤ Y) (hv : v ∈ Ioo (0:ℝ) 1) :
    i Y m ≤ i s v := by
  by_cases hV : v ≤ 1/2
  · have hL : L v ≤ 0 := by
      unfold L
      exact Real.log_nonpos (div_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)) ((div_le_one (sub_pos.mpr hv.2)).2 (by linarith))
    have hcomp : i Y v ≤ i s v := by
      unfold i
      exact mul_le_mul_of_nonpos_right (by linarith [f_antitone hsY]) hL
    exact (i_minimum hY hm hd hv).trans hcomp
  · have hL : 0 ≤ L v := by
      unfold L
      apply Real.log_nonneg
      exact (le_div_iff₀ (sub_pos.mpr hv.2)).mpr (by linarith)
    have hh : 0 ≤ i s v := mul_nonneg (by linarith [f_le_half hs]) hL
    exact (i_minimum_neg hY hm).le.trans hh

theorem i_right_strictMono {Y m : ℝ} (hY : 0 < Y)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0) :
    StrictMonoOn (i Y) (Ico m 1) := by
  have hm0 := (f_pos Y).trans hm.1
  have hm1 : m < 1 := by linarith [hm.2]
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    exact (i_deriv Y x (hm0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(i_deriv Y x (hm0.trans hx.1) hx.2).deriv]
    have hD := D_strictMono hY (show m ∈ Ioo (0:ℝ) 1 from ⟨hm0,hm1⟩)
      (show x ∈ Ioo (0:ℝ) 1 from ⟨hm0.trans hx.1,hx.2⟩) hx.1
    rwa [hd] at hD

theorem high_entropy_state (Y z : ℝ) (hY : 0 < Y) :
    ∃ v ∈ Ico (1/2:ℝ) 1, z ≤ i Y v := by
  let c := 1/2-f Y
  have hc : 0 < c := by dsimp [c]; linarith [f_lt_half hY]
  let T := (max z 0+1)/c
  have ht : 0 < T := by unfold T; positivity
  let v := 1-f T
  have hfT := f_pos T
  have hv1 : v < 1 := by unfold v; linarith
  have hv2 : 1/2 ≤ v := by unfold v; linarith [f_le_half ht.le]
  have hL : L v = T := by
    unfold L v f
    have he := Real.exp_pos T
    have hratio : (1-1/(1+Real.exp T))/(1-(1-1/(1+Real.exp T))) = Real.exp T := by
      rw [show 1-(1-1/(1+Real.exp T))=1/(1+Real.exp T) by ring]
      field_simp; ring
    rw [hratio,Real.log_exp]
  refine ⟨v,⟨hv2,hv1⟩,?_⟩
  have hmul : c*T ≤ (v-f Y)*T := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) ht.le
  have hTeq : c*T = max z 0+1 := by
    dsimp [T]
    rw [mul_comm,div_mul_cancel₀ _ hc.ne']
  rw [hTeq] at hmul
  unfold i
  rw [hL]
  linarith [le_max_left z 0]

/-- The increasing branch covers the full half-line without any inverse
function hypothesis; uniqueness is from the strict derivative theorem. -/
theorem right_branch_exists_unique {Y m z : ℝ} (hY : 0 < Y)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0)
    (hz : i Y m ≤ z) :
    ∃! v, v ∈ Ico m 1 ∧ i Y v = z := by
  obtain ⟨w,hw,hzw⟩ := high_entropy_state Y z hY
  have hmw : m ≤ w := hm.2.le.trans hw.1
  have hm0 := (f_pos Y).trans hm.1
  have hcont : ContinuousOn (i Y) (Icc m w) := by
    intro x hx
    exact (i_deriv Y x (hm0.trans_le hx.1) (hx.2.trans_lt hw.2)).continuousAt.continuousWithinAt
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc hmw hcont (show z ∈ Icc (i Y m) (i Y w) from ⟨hz,hzw⟩)
  have hv0 : v ∈ Ico m 1 := ⟨hv.1,hv.2.trans_lt hw.2⟩
  refine ⟨v,⟨hv0,heq⟩,?_⟩
  intro x hx
  apply (i_right_strictMono hY hm hd).injOn hx.1 hv0
  rw [hx.2,heq]

theorem finite_frontier_from_support {Y m Γ J Q : ℝ} (hY : 0 < Y) (hΓ : 0 < Γ)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0) (hJ : Γ*i Y m ≤ J)
    (hsupport : ∀ w ∈ Ioo (0:ℝ) 1, 0 < D (f Y) w →
      Q - (Y/D (f Y) w)*J ≤ Γ*h Y w (Y/D (f Y) w)) :
    ∃ v ∈ Ico m 1, i Y v = J/Γ ∧ Q ≤ Γ*q Y v := by
  have hz : i Y m ≤ J/Γ := (le_div_iff₀ hΓ).mpr (by linarith)
  obtain ⟨v,⟨hv,he⟩,_⟩ := right_branch_exists_unique hY hm hd hz
  have he' : Γ*i Y v = J := by rw [he,mul_comm,div_mul_cancel₀ _ hΓ.ne']
  refine ⟨v,hv,he,?_⟩
  have hm0 := (f_pos Y).trans hm.1
  have hm1 : m < 1 := by linarith [hm.2]
  have hsup : ∀ w ∈ Ico m 1, m < w → J ≤ Γ*i Y w → Q ≤ Γ*q Y w := by
    intro w hw hmw hjw
    have hw' : w ∈ Ioo (0:ℝ) 1 := ⟨hm0.trans hmw,hw.2⟩
    have hD := D_strictMono hY (show m ∈ Ioo (0:ℝ) 1 from ⟨hm0,hm1⟩) hw' hmw
    rw [hd] at hD
    have hh := hsupport w hw' hD
    have hn := mul_le_mul_of_nonneg_left hjw (div_nonneg hY.le hD.le)
    unfold h at hh
    nlinarith
  by_cases hv' : m < v
  · exact hsup v hv hv' he'.symm.le
  have hvm : v = m := le_antisymm (le_of_not_gt hv') hv.1
  subst v
  by_contra! hfail
  let δ := min ((1-m)/2) ((Q-Γ*q Y m)/(2*Γ*Y))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (sub_pos.mpr hfail) (by positivity))
  have hδ1 : δ ≤ (1-m)/2 := min_le_left _ _
  have hδ2 : δ ≤ (Q-Γ*q Y m)/(2*Γ*Y) := min_le_right _ _
  have hw : m+δ ∈ Ico m 1 := ⟨by linarith,by linarith⟩
  have hi := (i_right_strictMono hY hm hd) (show m ∈ Ico m 1 from ⟨le_rfl,hm1⟩) hw (show m < m+δ by linarith)
  have hh := hsup (m+δ) hw (by linarith) (he' ▸ mul_le_mul_of_nonneg_left hi.le hΓ.le)
  have hδ3 := (le_div_iff₀ (show 0 < 2*Γ*Y by positivity)).mp hδ2
  unfold q at hh hδ3 hfail
  nlinarith

end HeatCeiling

#print axioms HeatCeiling.minimizer_exists
#print axioms HeatCeiling.every_i_above_minimum
#print axioms HeatCeiling.i_right_strictMono
#print axioms HeatCeiling.high_entropy_state
#print axioms HeatCeiling.right_branch_exists_unique

#print axioms HeatCeiling.finite_frontier_from_support

end

/-! Source module: PhysicalFiniteFrontier -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

theorem spectral_entropy_floor (s : κ → ℝ) (K : κ → Matrix ι ι ℂ)
    (p : ι → ℝ) {Y m : ℝ} (hY : 0 < Y)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0)
    (hp : ∀ j, 0 < p j) (hpsum : ∑ j,p j = 1)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ‖bathBudgetMatrix s K‖ * i Y m ≤ spectralEntropy s K p := by
  let wt (j : κ × ι × ι) := weight (s j.1) (p j.2.1) (p j.2.2) (Complex.normSq (K j.1 j.2.1 j.2.2))
  have hbudget : ∑ j,wt j ≤ ‖bathBudgetMatrix s K‖ := matrix_budget_bound s K p (fun j => (hp j).le) hpsum
  calc
    _ ≤ (∑ j, wt j)*i Y m := mul_le_mul_of_nonpos_right hbudget (i_minimum_neg hY hm).le
    _ = ∑ j, wt j*i Y m := Finset.sum_mul _ _ _
    _ ≤ ∑ j, wt j*i (s j.1) (pop (p j.2.1) (p j.2.2)) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left (every_i_above_minimum hY hm hd (hs j.1) (hsY j.1) (pop_mem (hp _) (hp _)))
      dsimp [wt,weight]
      have h1 := hp j.2.1
      have h2 := hp j.2.2
      have hn := Complex.normSq_nonneg (K j.1 j.2.1 j.2.2)
      positivity
    _ = _ := by
      unfold spectralEntropy wt
      simp_rw [(spectral_pair_terms _ _ _ _ (hp _) (hp _)).2]

theorem physical_finite_frontier_unital (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : (A t).trace = 1)
    (hVel : V t = physicalVelocity s K H (A t) + neutralVelocity L (A t))
    (hY : 0 < Y) (hΓ : 0 < ‖bathBudgetMatrix s K‖)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ J m v : ℝ, HasDerivAt (fun z => densityEntropy (A z)) J t ∧
      m ∈ Ioo (f Y) (1/2) ∧ D (f Y) m = 0 ∧ v ∈ Ico m 1 ∧
      i Y v = J/‖bathBudgetMatrix s K‖ ∧ heatRate s K (A t) ≤ ‖bathBudgetMatrix s K‖*q Y v := by
  let hAt := hA t ht
  let p := hAt.eigenvalues
  have hp : ∀ j, 0 < p j := by
    intro j
    have hm : p j ∈ spectrum ℝ (A t) := by
      rw [hAt.spectrum_real_eq_range_eigenvalues]
      exact ⟨j,rfl⟩
    exact ha.trans_le (hspec t ht hm).1
  have hpsum : ∑ j,p j = 1 := by
    have htC := cfc_trace_eq_spectral (A t) hAt (id : ℝ → ℝ)
    rw [cfc_id ℝ (A t) hAt.isSelfAdjoint,htr] at htC
    have hr := congrArg Complex.re htC
    simpa [p,Complex.re_sum] using hr.symm
  have hVtr : (V t).trace = 0 := by
    rw [hVel,Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  have hder := entropyTrace_deriv_tracezero A V U hU ha hab ht hA hspec hAV hM hV hVtr
  let J := -((cfc Real.log (A t))*V t).trace.re
  have hJder : HasDerivAt (fun z => densityEntropy (A z)) J t := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
    simpa only [densityEntropy,J,Complex.reCLM_apply,Function.comp_def,Complex.neg_re] using hh
  have hJ : spectralEntropy s (eigJump (A t) hAt K) p ≤ J := by
    dsimp [J]
    rw [hVel,mul_add,Matrix.trace_add,Complex.add_re,neg_add]
    rw [actual_entropy_velocity_eq_spectral (A t) hAt s K H hp]
    linarith [actual_neutral_entropy_nonneg (A t) hAt L hL hp]
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  have hfloor := spectral_entropy_floor s (eigJump (A t) hAt K) p hY hm hd hp hpsum hs hsY
  unfold eigJump at hfloor
  rw [budget_basis hAt.eigenvectorUnitary,basisMap_norm] at hfloor
  have hall : ∀ w ∈ Ioo (0:ℝ) 1, 0 < D (f Y) w →
    heatRate s K (A t) - (Y/D (f Y) w)*J ≤ ‖bathBudgetMatrix s K‖*h Y w (Y/D (f Y) w) := by
    intro w hw hD
    obtain ⟨J',hder',hineq⟩ := physical_instantaneous_support_unital A V U s K H L hL hU ha hab ht hA hspec hAV hM hV htr hVel hY hw hD hs hsY
    rw [hder'.unique hJder] at hineq
    exact hineq
  obtain ⟨v,hv,he,hq⟩ := finite_frontier_from_support hY hΓ hm hd (hfloor.trans hJ) hall
  exact ⟨J,m,v,hJder,hm,hd,hv,he,hq⟩

end HeatCeiling

#print axioms HeatCeiling.spectral_entropy_floor
#print axioms HeatCeiling.physical_finite_frontier_unital

end

/-! Source module: PhysicalThermalChain -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

def thermalEntropyRate (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) : ℝ :=
  -((cfc Real.log A)*bathVelocity s K A).trace.re

theorem thermal_entropy_eq_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (hp : ∀ j, 0 < hA.eigenvalues j) :
    thermalEntropyRate s K A = spectralEntropy s (eigJump A hA K) hA.eigenvalues := by
  have hh := actual_entropy_velocity_eq_spectral A hA s K (0 : Matrix ι ι ℂ) hp
  rw [physicalVelocity_paired] at hh
  simpa [thermalEntropyRate] using hh

theorem physical_thermal_chain (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : (A t).trace = 1)
    (hVel : V t = physicalVelocity s K H (A t) + neutralVelocity L (A t))
    (hY : 0 < Y) (hΓ : 0 < ‖bathBudgetMatrix s K‖)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ J m v w : ℝ, HasDerivAt (fun z => densityEntropy (A z)) J t ∧
      m ∈ Ioo (f Y) (1/2) ∧ D (f Y) m = 0 ∧ v ∈ Ico m 1 ∧ w ∈ Ico m 1 ∧
      ‖bathBudgetMatrix s K‖*i Y m ≤ thermalEntropyRate s K (A t) ∧
      i Y v = thermalEntropyRate s K (A t)/‖bathBudgetMatrix s K‖ ∧
      i Y w = J/‖bathBudgetMatrix s K‖ ∧
      heatRate s K (A t) ≤ ‖bathBudgetMatrix s K‖*q Y v ∧
      ‖bathBudgetMatrix s K‖*q Y v ≤ ‖bathBudgetMatrix s K‖*q Y w ∧
      ‖bathBudgetMatrix s K‖*q Y w ≤ ‖bathBudgetMatrix s K‖*q Y (1/2)+(Y/D (f Y) (1/2))*J := by
  obtain ⟨J,m,w,hder,hm,hd,hw,hew,hqw⟩ :=
    physical_finite_frontier_unital A V U s K H L hL hU ha hab ht hA hspec hAV hM hV htr hVel hY hΓ hs hsY
  let hAt := hA t ht
  let p := hAt.eigenvalues
  have hp : ∀ j, 0 < p j := by
    intro j
    have hm' : p j ∈ spectrum ℝ (A t) := by
      rw [hAt.spectrum_real_eq_range_eigenvalues]
      exact ⟨j,rfl⟩
    exact ha.trans_le (hspec t ht hm').1
  have hpsum : ∑ j,p j = 1 := by
    have htC := cfc_trace_eq_spectral (A t) hAt (id : ℝ → ℝ)
    rw [cfc_id ℝ (A t) hAt.isSelfAdjoint,htr] at htC
    have hr := congrArg Complex.re htC
    simpa [p,Complex.re_sum] using hr.symm
  have hJraw : J = -((cfc Real.log (A t))*V t).trace.re := by
    have hVtr : (V t).trace = 0 := by
      rw [hVel,Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
    have hdd := entropyTrace_deriv_tracezero A V U hU ha hab ht hA hspec hAV hM hV hVtr
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdd
    exact hder.unique (by simpa only [densityEntropy,Complex.reCLM_apply,Function.comp_def,Complex.neg_re] using hh)
  have hJ : thermalEntropyRate s K (A t) ≤ J := by
    rw [thermal_entropy_eq_spectral (A t) hAt s K hp,hJraw,hVel,mul_add,Matrix.trace_add,Complex.add_re,neg_add,
      actual_entropy_velocity_eq_spectral (A t) hAt s K H hp]
    linarith [actual_neutral_entropy_nonneg (A t) hAt L hL hp]
  have hfloor := spectral_entropy_floor s (eigJump (A t) hAt K) p hY hm hd hp hpsum hs hsY
  unfold eigJump at hfloor
  rw [budget_basis hAt.eigenvectorUnitary,basisMap_norm] at hfloor
  rw [thermal_entropy_eq_spectral (A t) hAt s K hp] 
  have hall : ∀ u ∈ Ioo (0:ℝ) 1, 0 < D (f Y) u →
    heatRate s K (A t)-(Y/D (f Y) u)*spectralEntropy s (eigJump (A t) hAt K) p
      ≤ ‖bathBudgetMatrix s K‖*h Y u (Y/D (f Y) u) := by
    intro u hu hD
    have hh := matrix_spectral_ceiling s (eigJump (A t) hAt K) p hY hu hD hp hpsum hs hsY
    unfold eigJump at hh
    rw [budget_basis hAt.eigenvectorUnitary,basisMap_norm] at hh
    rw [actual_heat_eq_spectral (A t) hAt]
    exact hh
  obtain ⟨v,hv,hev,hqv⟩ := finite_frontier_from_support hY hΓ hm hd hfloor hall
  have hiv : i Y v ≤ i Y w := by
    rw [hev,hew]
    change spectralEntropy s (eigJump (A t) hAt K) hAt.eigenvalues / _ ≤ _
    rw [← thermal_entropy_eq_spectral (A t) hAt s K hp]
    exact div_le_div_of_nonneg_right hJ hΓ.le
  have hvw : v ≤ w := (i_right_strictMono hY hm hd).le_iff_le hv hw |>.mp hiv
  have hqvw : ‖bathBudgetMatrix s K‖*q Y v ≤ ‖bathBudgetMatrix s K‖*q Y w := by
    unfold q; gcongr
  have hm0 := (f_pos Y).trans hm.1
  have hw' : w ∈ Ioo (0:ℝ) 1 := ⟨hm0.trans_le hw.1,hw.2⟩
  have htang := i_tangent hY.le (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num) hw'
  rw [i_half,zero_add] at htang
  have hh := mul_le_mul_of_nonneg_left htang (div_nonneg hY.le (D_half hY).2.le)
  have hcancel : Y/D (f Y) (1/2)*D (f Y) (1/2) = Y := div_mul_cancel₀ _ (D_half hY).2.ne'
  rw [← mul_assoc,hcancel] at hh
  have hbound := mul_le_mul_of_nonneg_left hh hΓ.le
  have heqw : ‖bathBudgetMatrix s K‖*i Y w = J := by rw [hew,mul_comm,div_mul_cancel₀ _ hΓ.ne']
  unfold q
  refine ⟨J,m,v,w,hder,hm,hd,hv,hw,hfloor,hev,hew,hqv,hqvw,?_⟩
  rw [show ‖bathBudgetMatrix s K‖*(Y/D (f Y) (1/2)*i Y w) = (Y/D (f Y) (1/2))*J by rw [← heqw]; ring] at hbound
  nlinarith

end HeatCeiling

#print axioms HeatCeiling.thermal_entropy_eq_spectral
#print axioms HeatCeiling.physical_thermal_chain

end

/-! Source module: ThermalTimeIntegration -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

def entropyRate (A V : ℝ → Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  -((cfc Real.log (A t))*V t).trace.re

theorem physical_entropy_derivative (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (hU : IsOpen U) {a b M t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (hVtr : (V t).trace = 0) :
    HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t := by
  have hder := entropyTrace_deriv_tracezero A V U hU ha hab ht hA hspec hAV hM hV hVtr
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hder
  simpa only [entropyRate,densityEntropy,Complex.reCLM_apply,Function.comp_def,Complex.neg_re] using hh

/-- Integrating each scalar supporting line, not a pointwise chosen inverse,
preserves its state-independent budget. -/
theorem integrate_support_line {F J Q : ℝ → ℝ} {t₀ t₁ Γ C lam : ℝ}
    (ht : t₀ ≤ t₁) (hJ : IntervalIntegrable J volume t₀ t₁)
    (hQ : IntervalIntegrable Q volume t₀ t₁)
    (hder : ∀ t ∈ Icc t₀ t₁, HasDerivAt F (J t) t)
    (hs : ∀ t ∈ Icc t₀ t₁, Q t-lam*J t ≤ Γ*C) :
    (∫ t in t₀..t₁, Q t) - lam*(F t₁-F t₀) ≤ (Γ*(t₁-t₀))*C := by
  have hh := intervalIntegral.integral_mono_on ht
    (hQ.sub (hJ.const_mul lam)) (intervalIntegrable_const (c:=Γ*C)) hs
  rw [intervalIntegral.integral_sub hQ (hJ.const_mul lam),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hh
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le ht] using hder) hJ
  rw [hft] at hh
  simpa [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hh

/-- Full-rank integrated physical support line, for arbitrary time-dependent
Hamiltonian. Heat and entropy rate are the literal matrix quantities. -/
theorem physical_integrated_support (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t₀ t₁ Y u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ ≤ t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : ∀ t ∈ Icc t₀ t₁, (A t).trace = 1)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity L (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁)
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    (∫ t in t₀..t₁, heatRate s K (A t)) -
      (Y/D (f Y) u)*(densityEntropy (A t₁)-densityEntropy (A t₀))
      ≤ (‖bathBudgetMatrix s K‖*(t₁-t₀))*h Y u (Y/D (f Y) u) := by
  have der : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t := by
    intro t ht'
    apply physical_entropy_derivative A V U hU ha hab (hUtime ht') hA hspec hAV hM hV
    rw [hVel t ht',Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  apply integrate_support_line ht hJ hQ der
  intro t ht'
  obtain ⟨J,hder,hineq⟩ := physical_instantaneous_support_unital A V U s K (H t) L hL hU ha hab (hUtime ht') hA hspec hAV hM hV (htr t ht') (hVel t ht') hY hu hd hs hsY
  rwa [hder.unique (der t ht')] at hineq

theorem physical_integrated_frontier (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t₀ t₁ Y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ < t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : ∀ t ∈ Icc t₀ t₁, (A t).trace = 1)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity L (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁)
    (hY : 0 < Y) (hΓ : 0 < ‖bathBudgetMatrix s K‖)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ m v : ℝ, m ∈ Ioo (f Y) (1/2) ∧ D (f Y) m = 0 ∧ v ∈ Ico m 1 ∧
      i Y v = (densityEntropy (A t₁)-densityEntropy (A t₀))/(‖bathBudgetMatrix s K‖*(t₁-t₀)) ∧
      (∫ t in t₀..t₁, heatRate s K (A t)) ≤ (‖bathBudgetMatrix s K‖*(t₁-t₀))*q Y v := by
  have der : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t := by
    intro t ht'
    apply physical_entropy_derivative A V U hU ha hab (hUtime ht') hA hspec hAV hM hV
    rw [hVel t ht',Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  have hfloor : ∀ t ∈ Icc t₀ t₁, ‖bathBudgetMatrix s K‖*i Y m ≤ entropyRate A V t := by
    intro t ht'
    obtain ⟨J,m',v,hd',hm',hz',hv,he,hq⟩ :=
      physical_finite_frontier_unital A V U s K (H t) L hL hU ha hab (hUtime ht') hA hspec hAV hM hV (htr t ht') (hVel t ht') hY hΓ hs hsY
    have hh : m = m' := (D_strictMono hY).injOn
      (show m ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩)
      (show m' ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm'.1,by linarith [hm'.2]⟩)
      (hd.trans hz'.symm)
    subst m'
    have hmono := (i_right_strictMono hY hm hd).monotoneOn
      (show m ∈ Ico m 1 from ⟨le_rfl,by linarith [hm.2]⟩) hv hv.1
    rw [he] at hmono
    rw [← hd'.unique (der t ht')]
    have hh := (le_div_iff₀ hΓ).mp hmono
    linarith
  have hmass := intervalIntegral.integral_mono_on ht.le
    (intervalIntegrable_const (c:=‖bathBudgetMatrix s K‖*i Y m)) hJ hfloor
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le ht.le] using der) hJ
  rw [intervalIntegral.integral_const,hft] at hmass
  have hmass' : (‖bathBudgetMatrix s K‖*(t₁-t₀))*i Y m ≤ densityEntropy (A t₁)-densityEntropy (A t₀) := by
    simpa [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hmass
  have hpos : 0 < ‖bathBudgetMatrix s K‖*(t₁-t₀) := mul_pos hΓ (sub_pos.mpr ht)
  obtain ⟨v,hv,he,hq⟩ := finite_frontier_from_support hY hpos hm hd hmass'
    (fun u hu hd => physical_integrated_support A V U s K H L hL hU ha hab ht.le hUtime hA hspec hAV hM hV htr hVel hJ hQ hY hu hd hs hsY)
  exact ⟨m,v,hm,hd,hv,he,hq⟩

end HeatCeiling

#print axioms HeatCeiling.physical_entropy_derivative
#print axioms HeatCeiling.integrate_support_line
#print axioms HeatCeiling.physical_integrated_support

#print axioms HeatCeiling.physical_integrated_frontier

end

/-! Source module: TimeNeutralIntegration -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
theorem physical_integrated_support_time_neutral (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ℝ → ν → Matrix ι ι ℂ) (hL : ∀ t, unitalBalance (L t))
    (hU : IsOpen U) {a b M t₀ t₁ Y u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ ≤ t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : ∀ t ∈ Icc t₀ t₁, (A t).trace = 1)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity (L t) (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁)
    (hY : 0 < Y) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < D (f Y) u)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    (∫ t in t₀..t₁, heatRate s K (A t)) -
      (Y/D (f Y) u)*(densityEntropy (A t₁)-densityEntropy (A t₀))
      ≤ (‖bathBudgetMatrix s K‖*(t₁-t₀))*h Y u (Y/D (f Y) u) := by
  have der : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t := by
    intro t ht'
    apply physical_entropy_derivative A V U hU ha hab (hUtime ht') hA hspec hAV hM hV
    rw [hVel t ht',Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  apply integrate_support_line ht hJ hQ der
  intro t ht'
  obtain ⟨J,hder,hineq⟩ := physical_instantaneous_support_unital A V U s K (H t) (L t) (hL t) hU ha hab (hUtime ht') hA hspec hAV hM hV (htr t ht') (hVel t ht') hY hu hd hs hsY
  rwa [hder.unique (der t ht')] at hineq

theorem physical_integrated_frontier_time_neutral (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ℝ → ν → Matrix ι ι ℂ) (hL : ∀ t, unitalBalance (L t))
    (hU : IsOpen U) {a b M t₀ t₁ Y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ < t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : ∀ t ∈ Icc t₀ t₁, (A t).trace = 1)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity (L t) (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁)
    (hY : 0 < Y) (hΓ : 0 < ‖bathBudgetMatrix s K‖)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    ∃ m v : ℝ, m ∈ Ioo (f Y) (1/2) ∧ D (f Y) m = 0 ∧ v ∈ Ico m 1 ∧
      i Y v = (densityEntropy (A t₁)-densityEntropy (A t₀))/(‖bathBudgetMatrix s K‖*(t₁-t₀)) ∧
      (∫ t in t₀..t₁, heatRate s K (A t)) ≤ (‖bathBudgetMatrix s K‖*(t₁-t₀))*q Y v := by
  have der : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t := by
    intro t ht'
    apply physical_entropy_derivative A V U hU ha hab (hUtime ht') hA hspec hAV hM hV
    rw [hVel t ht',Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  have hfloor : ∀ t ∈ Icc t₀ t₁, ‖bathBudgetMatrix s K‖*i Y m ≤ entropyRate A V t := by
    intro t ht'
    obtain ⟨J,m',v,hd',hm',hz',hv,he,hq⟩ :=
      physical_finite_frontier_unital A V U s K (H t) (L t) (hL t) hU ha hab (hUtime ht') hA hspec hAV hM hV (htr t ht') (hVel t ht') hY hΓ hs hsY
    have hh : m = m' := (D_strictMono hY).injOn
      (show m ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩)
      (show m' ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm'.1,by linarith [hm'.2]⟩)
      (hd.trans hz'.symm)
    subst m'
    have hmono := (i_right_strictMono hY hm hd).monotoneOn
      (show m ∈ Ico m 1 from ⟨le_rfl,by linarith [hm.2]⟩) hv hv.1
    rw [he] at hmono
    rw [← hd'.unique (der t ht')]
    have hh := (le_div_iff₀ hΓ).mp hmono
    linarith
  have hmass := intervalIntegral.integral_mono_on ht.le
    (intervalIntegrable_const (c:=‖bathBudgetMatrix s K‖*i Y m)) hJ hfloor
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le ht.le] using der) hJ
  rw [intervalIntegral.integral_const,hft] at hmass
  have hmass' : (‖bathBudgetMatrix s K‖*(t₁-t₀))*i Y m ≤ densityEntropy (A t₁)-densityEntropy (A t₀) := by
    simpa [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hmass
  have hpos : 0 < ‖bathBudgetMatrix s K‖*(t₁-t₀) := mul_pos hΓ (sub_pos.mpr ht)
  obtain ⟨v,hv,he,hq⟩ := finite_frontier_from_support hY hpos hm hd hmass'
    (fun u hu hd => physical_integrated_support_time_neutral A V U s K H L hL hU ha hab ht.le hUtime hA hspec hAV hM hV htr hVel hJ hQ hY hu hd hs hsY)
  exact ⟨m,v,hm,hd,hv,he,hq⟩

end HeatCeiling
#print axioms HeatCeiling.physical_integrated_support_time_neutral
#print axioms HeatCeiling.physical_integrated_frontier_time_neutral

end

/-! Source module: ThermalEntropyBound -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

theorem scalar_entropy_le_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ -x*Real.log x ∧ -x*Real.log x ≤ 1 := by
  constructor
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hx.le hx1)
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at hh
    nlinarith

theorem densityEntropy_bounded (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hp : ∀ j, 0 < hA.eigenvalues j) (htr : A.trace = 1) :
    0 ≤ densityEntropy A ∧ densityEntropy A ≤ (Fintype.card ι : ℝ) := by
  have htC := cfc_trace_eq_spectral A hA (id : ℝ → ℝ)
  rw [cfc_id ℝ A hA.isSelfAdjoint,htr] at htC
  have hr := congrArg Complex.re htC
  have hpsum : ∑ j,hA.eigenvalues j = 1 := by simpa [Complex.re_sum] using hr.symm
  have hle : ∀ j, hA.eigenvalues j ≤ 1 := by
    intro j
    rw [← hpsum]
    exact Finset.single_le_sum (f:=hA.eigenvalues) (fun k _ => (hp k).le) (Finset.mem_univ j)
  unfold densityEntropy
  rw [cfc_trace_eq_spectral A hA]
  simp only [Complex.re_sum,Complex.ofReal_re]
  constructor
  · exact Finset.sum_nonneg fun k _ => (scalar_entropy_le_one (hp k) (hle k)).1
  · calc
      _ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum fun k _ => (scalar_entropy_le_one (hp k) (hle k)).2
      _ = _ := by simp

theorem physical_mean_heat_bound (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ℝ → ν → Matrix ι ι ℂ) (hL : ∀ t, unitalBalance (L t))
    (hU : IsOpen U) {a b M t₀ t₁ Y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ < t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (htr : ∀ t ∈ Icc t₀ t₁, (A t).trace = 1)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity (L t) (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁)
    (hY : 0 < Y)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    (∫ t in t₀..t₁, heatRate s K (A t))/(t₁-t₀)
       ≤ ‖bathBudgetMatrix s K‖*q Y (1/2) +
          (Y/D (f Y) (1/2))*(Fintype.card ι : ℝ)/(t₁-t₀) := by
  have hhalf : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  have hd := (D_half hY).2
  have hh := physical_integrated_support_time_neutral A V U s K H L hL hU ha hab ht.le hUtime hA hspec hAV hM hV htr hVel hJ hQ hY hhalf hd hs hsY
  have hpos : ∀ t (ht' : t ∈ Icc t₀ t₁) j, 0 < (hA t (hUtime ht')).eigenvalues j := by
    intro t ht' j
    have hm := (hA t (hUtime ht')).eigenvalues_mem_spectrum_real j
    exact ha.trans_le (hspec t (hUtime ht') hm).1
  have ht0 : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl,ht.le⟩
  have ht1 : t₁ ∈ Icc t₀ t₁ := ⟨ht.le,le_rfl⟩
  have hlo := (densityEntropy_bounded (A t₀) (hA t₀ (hUtime ht0)) (hpos t₀ ht0) (htr t₀ ht0)).1
  have hhi := (densityEntropy_bounded (A t₁) (hA t₁ (hUtime ht1)) (hpos t₁ ht1) (htr t₁ ht1)).2
  have hsub : densityEntropy (A t₁)-densityEntropy (A t₀) ≤ (Fintype.card ι : ℝ) := by linarith
  have hrate := mul_le_mul_of_nonneg_left hsub (div_nonneg hY.le hd.le)
  unfold h at hh
  rw [i_half,mul_zero,sub_zero] at hh
  apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
  have hcancel : (Y/D (f Y) (1/2) * (Fintype.card ι : ℝ))/(t₁-t₀)*(t₁-t₀) =
    Y/D (f Y) (1/2)*(Fintype.card ι : ℝ) := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  rw [add_mul,hcancel]
  nlinarith

end HeatCeiling
#print axioms HeatCeiling.densityEntropy_bounded

#print axioms HeatCeiling.physical_mean_heat_bound

end

/-! Source module: QubitSharpness -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling

def qubitPop (u : ℝ) : Fin 2 → ℝ := ![1-u,u]
def qubitDensity (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonalDensity (qubitPop u)
def qubitJump : Matrix (Fin 2) (Fin 2) ℂ := fun x y => if x=0 ∧ y=1 then 1 else 0
def qubitBath (_k : Unit) : Matrix (Fin 2) (Fin 2) ℂ := qubitJump

theorem qubit_density_valid {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (qubitDensity u).PosDef ∧ (qubitDensity u).trace = 1 := by
  constructor
  · apply Matrix.PosDef.diagonal
    intro j
    fin_cases j
    · change (0:ℂ) < ((1-u:ℝ):ℂ)
      exact_mod_cast (sub_pos.mpr hu1)
    · change (0:ℂ) < (u:ℂ)
      exact_mod_cast hu
  · simp [qubitDensity,diagonalDensity,Matrix.trace,Fin.sum_univ_two,qubitPop]

theorem qubit_budget (s : ℝ) :
    bathBudgetMatrix (fun _ : Unit => s) qubitBath = ((1+Real.exp (-s):ℝ):ℂ) • 1 := by
  unfold bathBudgetMatrix qubitBath
  simp only [Finset.univ_unique,Finset.sum_singleton]
  congr 1
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,qubitJump]

theorem qubit_budget_norm (s : ℝ) :
    ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖ = 1+Real.exp (-s) := by
  rw [qubit_budget,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem qubit_pair_heat (s u : ℝ) :
    heatRate (fun _ : Unit => s) qubitBath (qubitDensity u) =
      s*current s (1-u) u 1 := by
  simp [heatRate,qubitBath,qubitDensity,pairHeat_diagonal,Fin.sum_univ_two,qubitJump,qubitPop,current,Complex.normSq]

theorem qubit_population_derivative (s u : ℝ) :
    pairedDissipator s qubitJump (qubitDensity u) =
      diagonalDensity ![current s (1-u) u 1,-current s (1-u) u 1] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [pairedDissipator,dissipator,qubitJump,qubitDensity,diagonalDensity,qubitPop,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.diagonal_apply,current]
  all_goals ring

theorem qubit_relaxation_derivative (s u t : ℝ) :
    HasDerivAt (waitPop s (1+Real.exp (-s)) u)
      (-current s (1-waitPop s (1+Real.exp (-s)) u t)
        (waitPop s (1+Real.exp (-s)) u t) 1) t := by
  let Γ := 1+Real.exp (-s)
  have hex := (Real.hasDerivAt_exp (-Γ*t)).comp t ((hasDerivAt_id t).const_mul (-Γ))
  have hh := (hex.const_mul (u-f s)).const_add (f s)
  change HasDerivAt (waitPop s Γ u) _ t at hh
  convert hh using 1
  unfold current waitPop Γ f
  have hs : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  field_simp
  nlinarith

theorem qubit_sharp_scalar (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    heatRate (fun _ : Unit => s) qubitBath (qubitDensity u) =
      ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖*q s u ∧
    current s (1-u) u 1*Real.log (u/(1-u)) =
      ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖*i s u := by
  rw [qubit_pair_heat,qubit_budget_norm]
  have hpair := spectral_pair_terms s (1-u) u 1 (by linarith) hu
  have hp : pop (1-u) u = u := by unfold pop; rw [show 1-u+u=1 by ring,div_one]
  have hw : weight s (1-u) u 1 = 1+Real.exp (-s) := by unfold weight; ring
  rw [hp,hw] at hpair
  exact ⟨hpair.1.symm,hpair.2.symm⟩

theorem qubit_spectrum (u x : ℝ) :
    x ∈ spectrum ℝ (qubitDensity u) → x = 1-u ∨ x = u := by
  intro hx
  have hh := spectrum.algebraMap_mem ℂ hx
  unfold qubitDensity diagonalDensity at hh
  rw [spectrum_diagonal] at hh
  obtain ⟨j,hj⟩ := hh
  fin_cases j
  · left
    have hr := congrArg Complex.re hj
    simpa [qubitPop] using hr.symm
  · right
    have hr := congrArg Complex.re hj
    simpa [qubitPop] using hr.symm

theorem qubit_cfc_diagonal (F : ℝ → ℝ) (u : ℝ) :
    cfc F (qubitDensity u) = diagonalDensity ![F (1-u),F u] := by
  have hA : (qubitDensity u).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro j
    simp [isSelfAdjoint_iff]
  by_cases he : u = 1-u
  · have hc : cfc F (qubitDensity u) = cfc (fun _ => F u) (qubitDensity u) := by
      apply cfc_congr
      intro x hx
      rcases qubit_spectrum u x hx with h|h
      · rw [h,← he]
      · rw [h]
    rw [hc,cfc_const (F u) _ hA.isSelfAdjoint]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [diagonalDensity,← he,Algebra.algebraMap_eq_smul_one]
  · let b := (F u-F (1-u))/(u-(1-u))
    let a := F (1-u)-b*(1-u)
    have ha : a+b*(1-u)=F (1-u) := by unfold a; ring
    have hb : a+b*u=F u := by
      unfold a b
      field_simp
      ; ring
    have hc : cfc F (qubitDensity u) = cfc (fun x => a+b*x) (qubitDensity u) := by
      apply cfc_congr
      intro x hx
      rcases qubit_spectrum u x hx with h|h
      · rw [h]; exact ha.symm
      · rw [h]; exact hb.symm
    rw [hc,cfc_const_add a (fun x => b*x) _ (by fun_prop) hA.isSelfAdjoint,cfc_const_mul_id b _ hA.isSelfAdjoint]
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [qubitDensity,diagonalDensity,qubitPop,Algebra.algebraMap_eq_smul_one,← Complex.ofReal_mul,← Complex.ofReal_add,hb]
    exact_mod_cast ha

theorem qubit_entropy (u : ℝ) : densityEntropy (qubitDensity u) = binaryS u := by
  unfold densityEntropy
  rw [qubit_cfc_diagonal]
  simp [diagonalDensity,Matrix.trace_diagonal,Fin.sum_univ_two,binaryS]
  ring

theorem qubit_matrix_deriv {u' t : ℝ} (P : ℝ → ℝ) (hp : HasDerivAt P u' t) :
    HasDerivAt (fun z => qubitDensity (P z))
      (diagonalDensity ![-u',u']) t := by
  let A := qubitDensity 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonalDensity ![-1,1]
  have hrepr : ∀ x : ℝ, qubitDensity x = A + x • B := by
    intro x
    ext r c
    fin_cases r <;> fin_cases c <;> simp [A,B,qubitDensity,qubitPop,diagonalDensity ,sub_eq_add_neg]
  have hv : u' • B = diagonalDensity ![-u',u'] := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [B,diagonalDensity]
  have hh := (hp.smul_const B).const_add A
  rw [hv] at hh
  simpa only [hrepr] using hh

theorem qubit_actual_wait (s u t : ℝ) :
    HasDerivAt (fun z => qubitDensity (waitPop s (1+Real.exp (-s)) u z))
      (pairedDissipator s qubitJump (qubitDensity (waitPop s (1+Real.exp (-s)) u t))) t := by
  have hh := qubit_matrix_deriv (waitPop s (1+Real.exp (-s)) u) (qubit_relaxation_derivative s u t)
  rw [qubit_population_derivative]
  simpa only [neg_neg] using hh

theorem qubit_actual_frontier (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    (qubitDensity u).PosDef ∧ (qubitDensity u).trace = 1 ∧
    heatRate (fun _ : Unit => s) qubitBath (qubitDensity u) = Γ*q s u ∧
    HasDerivAt (fun t => qubitDensity (waitPop s Γ u t))
      (pairedDissipator s qubitJump (qubitDensity u)) 0 ∧
    HasDerivAt (fun t => densityEntropy (qubitDensity (waitPop s Γ u t))) (Γ*i s u) 0 := by
  dsimp
  rw [qubit_budget_norm]
  obtain ⟨hpos,htr⟩ := qubit_density_valid hu hu1
  refine ⟨hpos,htr,?_,?_,?_⟩
  · simpa [qubit_budget_norm] using (qubit_sharp_scalar s u hu hu1).1
  · simpa only [waitPop_zero] using qubit_actual_wait s u 0
  · simp_rw [qubit_entropy]
    have hh := (cycle_entropy_deriv (s:=s) (Γ:=1+Real.exp (-s)) hu hu1).const_add (binaryS u)
    convert hh using 1
    ext t
    simp [cycleEntropyDrop]

end HeatCeiling

#print axioms HeatCeiling.qubit_density_valid
#print axioms HeatCeiling.qubit_budget_norm
#print axioms HeatCeiling.qubit_population_derivative
#print axioms HeatCeiling.qubit_relaxation_derivative
#print axioms HeatCeiling.qubit_sharp_scalar

#print axioms HeatCeiling.qubit_cfc_diagonal
#print axioms HeatCeiling.qubit_entropy

#print axioms HeatCeiling.qubit_actual_wait
#print axioms HeatCeiling.qubit_actual_frontier

end

/-! Source module: FeedbackKraus -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

def feedbackKraus0 (u w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalDensity ![Real.sqrt (m0g u w), Real.sqrt (m0e u w)]
def feedbackKraus1 (u w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalDensity ![Real.sqrt (m1g u w), Real.sqrt (m1e u w)]
def qubitFlip : Matrix (Fin 2) (Fin 2) ℂ := fun x y => if x ≠ y then 1 else 0

theorem feedback_kraus_complete {u w : ℝ} (hu : 1/2 < u) (hu1 : u < 1)
    (hw : 1-u ≤ w) (hwu : w ≤ u) :
    (feedbackKraus0 u w)ᴴ*feedbackKraus0 u w + (feedbackKraus1 u w)ᴴ*feedbackKraus1 u w = 1 := by
  obtain ⟨h0e,h1e,he,h0g,h1g,hg,_,_,_,_⟩ := feedback_diagonal_instrument hu hu1 hw hwu
  ext x y
  fin_cases x <;> fin_cases y <;> simp [feedbackKraus0,feedbackKraus1,diagonalDensity,← pow_two]
  · exact_mod_cast (show Real.sqrt (m0g u w)^2 + Real.sqrt (m1g u w)^2 = 1 by
      rw [Real.sq_sqrt h0g,Real.sq_sqrt h1g,hg])
  · exact_mod_cast (show Real.sqrt (m0e u w)^2 + Real.sqrt (m1e u w)^2 = 1 by
      rw [Real.sq_sqrt h0e,Real.sq_sqrt h1e,he])

theorem feedback_kraus_conditional {u w : ℝ} (hu : 1/2 < u) (hu1 : u < 1)
    (hw : 1-u ≤ w) (hwu : w ≤ u) :
    feedbackKraus0 u w*qubitDensity w*(feedbackKraus0 u w)ᴴ =
      ((1-mix u w : ℝ):ℂ) • qubitDensity u ∧
    feedbackKraus1 u w*qubitDensity w*(feedbackKraus1 u w)ᴴ =
      ((mix u w : ℝ):ℂ) • qubitDensity (1-u) := by
  obtain ⟨h0e,h1e,he,h0g,h1g,hg,h0e',h0g',h1e',h1g'⟩ := feedback_diagonal_instrument hu hu1 hw hwu
  constructor
  · ext x y
    fin_cases x <;> fin_cases y <;> simp [feedbackKraus0,qubitDensity,qubitPop,diagonalDensity]
    · exact_mod_cast (show Real.sqrt (m0g u w)*(1-w)*Real.sqrt (m0g u w)=(1-mix u w)*(1-u) by
        rw [mul_right_comm,← pow_two,Real.sq_sqrt h0g,mul_comm,h0g'])
    · exact_mod_cast (show Real.sqrt (m0e u w)*w*Real.sqrt (m0e u w)=(1-mix u w)*u by
        rw [mul_right_comm,← pow_two,Real.sq_sqrt h0e,mul_comm,h0e'])
  · ext x y
    fin_cases x <;> fin_cases y <;> simp [feedbackKraus1,qubitDensity,qubitPop,diagonalDensity]
    · exact_mod_cast (show Real.sqrt (m1g u w)*(1-w)*Real.sqrt (m1g u w)=mix u w*u by
        rw [mul_right_comm,← pow_two,Real.sq_sqrt h1g,mul_comm,h1g'])
    · exact_mod_cast (show Real.sqrt (m1e u w)*w*Real.sqrt (m1e u w)=mix u w*(1-u) by
        rw [mul_right_comm,← pow_two,Real.sq_sqrt h1e,mul_comm,h1e'])

theorem feedback_flip (u : ℝ) :
    qubitFlip*qubitDensity (1-u)*qubitFlipᴴ = qubitDensity u := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [qubitFlip,qubitDensity,qubitPop,diagonalDensity,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,Matrix.diagonal_apply]

theorem feedback_flip_unitary : qubitFlipᴴ*qubitFlip = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [qubitFlip,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]

end HeatCeiling
#print axioms HeatCeiling.feedback_kraus_complete
#print axioms HeatCeiling.feedback_kraus_conditional
#print axioms HeatCeiling.feedback_flip

#print axioms HeatCeiling.feedback_flip_unitary

end

/-! Source module: QubitCycleLimit -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

theorem wait_population_below {s Γ u : ℝ} (hΓ : 0 ≤ Γ) (hu : f s ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    waitPop s Γ u t ≤ u := by
  have he : Real.exp (-Γ*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold waitPop
  nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]

theorem wait_feedback_admissible {s Γ u : ℝ} (hs : 0 ≤ s) (hΓ : 0 ≤ Γ) (hu : 1/2 < u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1-u ≤ waitPop s Γ u t ∧ waitPop s Γ u t ≤ u := by
  have hh := (waitPop_deriv_zero s Γ u).continuousAt
  rw [ContinuousAt,waitPop_zero] at hh
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), 1-u < waitPop s Γ u t := hh.eventually (eventually_gt_nhds (by linarith))
  have hl' : ∀ᶠ t in 𝓝[>] (0:ℝ), 1-u < waitPop s Γ u t := hl.filter_mono nhdsWithin_le_nhds
  filter_upwards [hl',self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t hlt ht
  exact ⟨hlt.le,wait_population_below hΓ (by linarith [f_le_half hs]) ht.le⟩

theorem qubit_cycle_rates (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    Tendsto (fun t => (densityEntropy (qubitDensity (waitPop s Γ u t)) -
      densityEntropy (qubitDensity u))/t) (𝓝[>] 0) (𝓝 (Γ*i s u)) ∧
    Tendsto (fun t => cycleHeat s Γ u t/t) (𝓝[>] 0) (𝓝 (Γ*q s u)) := by
  dsimp
  rw [qubit_budget_norm]
  simp_rw [qubit_entropy]
  have h₁ := (cycle_entropy_deriv (s:=s) (Γ:=1+Real.exp (-s)) hu hu1).tendsto_slope_zero_right
  have h₂ := (cycle_heat_deriv s (1+Real.exp (-s)) u).tendsto_slope_zero_right
  constructor
  · simpa [cycleEntropyDrop,waitPop_zero,div_eq_mul_inv,mul_comm] using h₁
  · simpa [cycleHeat,div_eq_mul_inv,mul_comm] using h₂

theorem qubit_cycle_heat_derivative (s u t : ℝ) :
    HasDerivAt (cycleHeat s (1+Real.exp (-s)) u)
      (heatRate (fun _ : Unit => s) qubitBath
        (qubitDensity (waitPop s (1+Real.exp (-s)) u t))) t := by
  let Γ := 1+Real.exp (-s)
  have hex := (Real.hasDerivAt_exp (-Γ*t)).comp t ((hasDerivAt_id t).const_mul (-Γ))
  have hh := ((hasDerivAt_const t (1:ℝ)).sub hex).const_mul (s*(u-f s))
  change HasDerivAt (cycleHeat s Γ u) _ t at hh
  rw [qubit_pair_heat]
  convert hh using 1
  have hf : Γ*f s = Real.exp (-s) := by
    unfold Γ f
    have hs : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    field_simp
    linarith
  have he : current s (1-waitPop s Γ u t) (waitPop s Γ u t) 1 =
      Γ*(waitPop s Γ u t-f s) := by unfold current Γ; unfold Γ at hf; ring_nf at hf ⊢; linarith
  rw [he]
  unfold waitPop
  ring

theorem qubit_cycle_heat_actual (s u t : ℝ) :
    (∫ r in 0..t, heatRate (fun _ : Unit => s) qubitBath
        (qubitDensity (waitPop s (1+Real.exp (-s)) u r))) =
      cycleHeat s (1+Real.exp (-s)) u t := by
  have hint : IntervalIntegrable (fun r => heatRate (fun _ : Unit => s) qubitBath
        (qubitDensity (waitPop s (1+Real.exp (-s)) u r))) volume 0 t := by
    apply Continuous.intervalIntegrable
    simp_rw [qubit_pair_heat]
    unfold current waitPop
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => qubit_cycle_heat_derivative s u r) hint
  simpa [cycleHeat] using hh

end HeatCeiling
#print axioms HeatCeiling.wait_feedback_admissible
#print axioms HeatCeiling.qubit_cycle_rates

#print axioms HeatCeiling.qubit_cycle_heat_actual

end

/-! Source module: ActualFeedbackCycle -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

/-- For arbitrarily short waits, the two actual physical Kraus outcomes
followed by a conditional unitary flip reset the qubit exactly to its initial
state with outcome weights summing to one. -/
theorem actual_feedback_cycle (s u : ℝ) (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let w := waitPop s (1+Real.exp (-s)) u t
      (feedbackKraus0 u w)ᴴ*feedbackKraus0 u w + (feedbackKraus1 u w)ᴴ*feedbackKraus1 u w = 1 ∧
      feedbackKraus0 u w*qubitDensity w*(feedbackKraus0 u w)ᴴ =
        ((1-mix u w:ℝ):ℂ) • qubitDensity u ∧
      qubitFlip*(feedbackKraus1 u w*qubitDensity w*(feedbackKraus1 u w)ᴴ)*qubitFlipᴴ =
        ((mix u w:ℝ):ℂ) • qubitDensity u ∧
      0 ≤ mix u w ∧ mix u w ≤ 1 := by
  filter_upwards [wait_feedback_admissible hs (show 0 ≤ 1+Real.exp (-s) by positivity) hu] with t ht
  dsimp
  obtain ⟨h0,h1⟩ := feedback_kraus_conditional hu hu1 ht.1 ht.2
  obtain ⟨hr,hr1,_,_,_⟩ := feedback_mix hu hu1 ht.1 ht.2
  refine ⟨feedback_kraus_complete hu hu1 ht.1 ht.2,h0,?_,hr,hr1⟩
  rw [h1,Matrix.mul_smul,Matrix.smul_mul,feedback_flip]
  rfl

theorem actual_feedback_heat_entropy_rates (s u : ℝ) (_hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    Tendsto (fun t => (∫ r in 0..t, heatRate (fun _ : Unit => s) qubitBath
        (qubitDensity (waitPop s Γ u r)))/t) (𝓝[>] 0) (𝓝 (Γ*q s u)) ∧
    Tendsto (fun t => (densityEntropy (qubitDensity (waitPop s Γ u t))-
      densityEntropy (qubitDensity u))/t) (𝓝[>] 0) (𝓝 (Γ*i s u)) := by
  have hh := qubit_cycle_rates s u (by linarith) hu1
  dsimp at hh ⊢
  rw [qubit_budget_norm] at hh ⊢
  simp_rw [qubit_cycle_heat_actual]
  exact ⟨hh.2,hh.1⟩

end HeatCeiling
#print axioms HeatCeiling.actual_feedback_cycle
#print axioms HeatCeiling.actual_feedback_heat_entropy_rates

end

/-! Source module: FeedbackLedger -/
noncomputable section
open Set
open scoped BigOperators
namespace HeatCeiling
variable {α : Type*} [Fintype α]

/-- Finite adaptive histories: each segment has a nonnegative branch
probability; Q and ΔS are conditional integrated heat and entropy. The
entropy-removal ledger supplies the sum of all continuous entropy changes.
This is the assembly lemma, not an asserted quantum measurement law. -/
theorem finite_feedback_frontier (p duration Q ΔS : α → ℝ)
    {Γ τ Y m I S₀ S₁ : ℝ} (hY : 0 < Y) (hΓ : 0 < Γ) (hτ : 0 < τ)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0)
    (hp : ∀ k, 0 ≤ p k) (hclock : ∑ k,p k*duration k = τ)
    (hledger : ∑ k,p k*ΔS k = I+S₁-S₀)
    (hfloor : ∀ k, Γ*duration k*i Y m ≤ ΔS k)
    (hsupport : ∀ k w, w ∈ Ioo (0:ℝ) 1 → 0 < D (f Y) w →
      Q k-(Y/D (f Y) w)*ΔS k ≤ Γ*duration k*h Y w (Y/D (f Y) w)) :
    ∃ v ∈ Ico m 1, i Y v = (I+S₁-S₀)/(Γ*τ) ∧ ∑ k,p k*Q k ≤ Γ*τ*q Y v := by
  have hfloor' : Γ*τ*i Y m ≤ I+S₁-S₀ := by
    calc
      _ = ∑ k,p k*(Γ*duration k*i Y m) := by
        rw [← hclock,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ ∑ k,p k*ΔS k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfloor k) (hp k)
      _ = _ := hledger
  apply finite_frontier_from_support hY (mul_pos hΓ hτ) hm hd hfloor'
  intro w hw hD
  let lam := Y/D (f Y) w
  calc
    _ = ∑ k,p k*(Q k-lam*ΔS k) := by
      change (∑ k,p k*Q k)-lam*(I+S₁-S₀) = _
      rw [← hledger,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ ∑ k,p k*(Γ*duration k*h Y w lam) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsupport k w hw hD) (hp k)
    _ = _ := by
      rw [← hclock,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring

end HeatCeiling
#print axioms HeatCeiling.finite_feedback_frontier

end

/-! Source module: FeedbackRepetition -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Waiting map on the reachable diagonal sector of the physical qubit.
The off-diagonal extension is irrelevant to the following invariant;
we do not claim this is the Lindblad flow on arbitrary coherent inputs. -/
def recordedWait (s t : ℝ) (ρ : QubitMatrix) : QubitMatrix :=
  (Real.exp (-(1+Real.exp (-s))*t):ℂ) • ρ +
    (((1-Real.exp (-(1+Real.exp (-s))*t)):ℝ):ℂ) • ρ.trace • qubitDensity (f s)

theorem recordedWait_scaled (s u t r : ℝ) :
    recordedWait s t ((r:ℂ) • qubitDensity u) =
      (r:ℂ) • qubitDensity (waitPop s (1+Real.exp (-s)) u t) := by
  have htr : (qubitDensity u).trace = 1 := by
    simp [qubitDensity,diagonalDensity,Matrix.trace,Fin.sum_univ_two,qubitPop]
  rw [recordedWait,Matrix.trace_smul,htr,smul_eq_mul,mul_one]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [qubitDensity,diagonalDensity,qubitPop,waitPop]
  all_goals ring

theorem recordedWait_physical_deriv (s u t r : ℝ) :
    HasDerivAt (fun z => recordedWait s z ((r:ℂ) • qubitDensity u))
      ((r:ℂ) • pairedDissipator s qubitJump
        (qubitDensity (waitPop s (1+Real.exp (-s)) u t))) t := by
  simp_rw [recordedWait_scaled]
  exact (qubit_actual_wait s u t).const_smul (r:ℂ)

def recordedOutcome (s u t : ℝ) (b : Bool) (ρ : QubitMatrix) : QubitMatrix :=
  let w := waitPop s (1+Real.exp (-s)) u t
  let R := recordedWait s t ρ
  if b then qubitFlip*(feedbackKraus1 u w*R*(feedbackKraus1 u w)ᴴ)*qubitFlipᴴ
  else feedbackKraus0 u w*R*(feedbackKraus0 u w)ᴴ

def outcomeWeight (u w : ℝ) (b : Bool) : ℝ := if b then mix u w else 1-mix u w

theorem recordedOutcome_scaled (s u t r : ℝ) (b : Bool)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordedOutcome s u t b ((r:ℂ) • qubitDensity u) =
      ((r*outcomeWeight u (waitPop s (1+Real.exp (-s)) u t) b:ℝ):ℂ) • qubitDensity u := by
  obtain ⟨h0,h1⟩ := feedback_kraus_conditional hu hu1 hwl hwu
  unfold recordedOutcome outcomeWeight
  simp only [recordedWait_scaled]
  cases b
  · simp only [Bool.false_eq_true,ite_false,Matrix.mul_smul,Matrix.smul_mul,h0,smul_smul]
    congr 1
    push_cast
    ring
  · simp only [ite_true,Matrix.mul_smul,Matrix.smul_mul,h1,feedback_flip,smul_smul]
    congr 1
    push_cast
    ring

def recordedRun (s u t : ℝ) : List Bool → QubitMatrix → QubitMatrix
  | [],ρ => ρ
  | b::bs,ρ => recordedRun s u t bs (recordedOutcome s u t b ρ)

def recordWeight (u w : ℝ) : List Bool → ℝ
  | [] => 1
  | b::bs => outcomeWeight u w b*recordWeight u w bs

theorem all_record_states (s u t r : ℝ) (l : List Bool)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordedRun s u t l ((r:ℂ) • qubitDensity u) =
      ((r*recordWeight u (waitPop s (1+Real.exp (-s)) u t) l:ℝ):ℂ) • qubitDensity u := by
  induction l generalizing r with
  | nil => simp [recordedRun,recordWeight]
  | cons b bs ih =>
    rw [recordedRun,recordedOutcome_scaled s u t r b hu hu1 hwl hwu,ih,recordWeight,mul_assoc]

theorem all_record_masses_nonneg {u w : ℝ} (l : List Bool)
    (hu : 1/2 < u) (hu1 : u < 1) (hwl : 1-u ≤ w) (hwu : w ≤ u) :
    0 ≤ recordWeight u w l := by
  obtain ⟨hr,hr1,_,_,_⟩ := feedback_mix hu hu1 hwl hwu
  induction l with
  | nil => simp [recordWeight]
  | cons b bs ih =>
    rw [recordWeight]
    apply mul_nonneg _ ih
    cases b <;> simp [outcomeWeight,hr,hr1]

/-- Total trace over every binary continuation of fixed length. -/
def recordMass (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,ρ => ρ.trace.re
  | n+1,ρ => recordMass s u t n (recordedOutcome s u t false ρ) +
             recordMass s u t n (recordedOutcome s u t true ρ)

/-- Expected heat accumulated across the whole finite binary tree.
Each current is actual heat evaluated along the scaled reachable wait. -/
def recordHeat (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,_ => 0
  | n+1,ρ => (∫ z in 0..t,heatRate (fun _ : Unit => s) qubitBath (recordedWait s z ρ)) +
      recordHeat s u t n (recordedOutcome s u t false ρ) +
      recordHeat s u t n (recordedOutcome s u t true ρ)

theorem all_record_mass (s u t r : ℝ) (n : ℕ)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordMass s u t n ((r:ℂ) • qubitDensity u) = r := by
  have htr := (qubit_density_valid (show 0 < u by linarith) hu1).2
  induction n generalizing r with
  | zero => simp [recordMass,Matrix.trace_smul,htr]
  | succ n ih => 
    rw [recordMass,recordedOutcome_scaled s u t r false hu hu1 hwl hwu,
      recordedOutcome_scaled s u t r true hu hu1 hwl hwu,ih,ih]
    simp [outcomeWeight]
    ring

theorem scaled_heat (s : ℝ) (ρ : QubitMatrix) (r : ℝ) :
    heatRate (fun _ : Unit => s) qubitBath ((r:ℂ) • ρ) =
      r*heatRate (fun _ : Unit => s) qubitBath ρ := by
  unfold heatRate pairHeat
  simp [Matrix.trace_smul,Complex.mul_re,Finset.univ_unique]
  ring

theorem all_record_heat (s u t r : ℝ) (n : ℕ)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordHeat s u t n ((r:ℂ) • qubitDensity u) =
      r*(n:ℝ)*cycleHeat s (1+Real.exp (-s)) u t := by
  induction n generalizing r with
  | zero => simp [recordHeat]
  | succ n ih =>
    rw [recordHeat,recordedOutcome_scaled s u t r false hu hu1 hwl hwu,
      recordedOutcome_scaled s u t r true hu hu1 hwl hwu,ih,ih]
    simp_rw [recordedWait_scaled,scaled_heat]
    rw [intervalIntegral.integral_const_mul,qubit_cycle_heat_actual]
    simp [outcomeWeight]
    ring

/-- The contribution to mean conditional entropy of an unnormalized record
state, with zero probability contributing zero. -/
def recordEntropyMass (ρ : QubitMatrix) : ℝ :=
  ρ.trace.re*densityEntropy (((ρ.trace.re)⁻¹:ℝ) • ρ)

theorem qubit_trace_one (u : ℝ) : (qubitDensity u).trace = 1 := by
  simp [qubitDensity,diagonalDensity,Matrix.trace,Fin.sum_univ_two,qubitPop]

theorem recordEntropyMass_scaled (r u : ℝ) :
    recordEntropyMass ((r:ℂ) • qubitDensity u) = r*densityEntropy (qubitDensity u) := by
  unfold recordEntropyMass
  rw [Matrix.trace_smul,qubit_trace_one,smul_eq_mul,mul_one,Complex.ofReal_re]
  by_cases hr : r=0
  · simp [hr]
  have hnorm : r⁻¹ • ((r:ℂ) • qubitDensity u) = qubitDensity u := by
    change ((r⁻¹:ℝ):ℂ) • ((r:ℂ) • qubitDensity u) = _
    rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr,Complex.ofReal_one,one_smul]
  rw [hnorm]

/-- True removal at an efficient measurement followed by conditional flip:
pre-measurement mean entropy minus mean post-outcome entropy (no label cost
surrogate). -/
def recordedRemoval (s u t : ℝ) (ρ : QubitMatrix) : ℝ :=
  recordEntropyMass (recordedWait s t ρ) -
  recordEntropyMass (recordedOutcome s u t false ρ) -
  recordEntropyMass (recordedOutcome s u t true ρ)

def recordTotalRemoval (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,_ => 0
  | n+1,ρ => recordedRemoval s u t ρ +
      recordTotalRemoval s u t n (recordedOutcome s u t false ρ) +
      recordTotalRemoval s u t n (recordedOutcome s u t true ρ)

theorem recordedRemoval_scaled (s u t r : ℝ)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordedRemoval s u t ((r:ℂ) • qubitDensity u) =
      r*(densityEntropy (qubitDensity (waitPop s (1+Real.exp (-s)) u t))-
         densityEntropy (qubitDensity u)) := by
  unfold recordedRemoval
  rw [recordedWait_scaled,recordedOutcome_scaled s u t r false hu hu1 hwl hwu,
    recordedOutcome_scaled s u t r true hu hu1 hwl hwu]
  simp_rw [recordEntropyMass_scaled]
  simp [outcomeWeight]
  ring

theorem all_record_removal (s u t r : ℝ) (n : ℕ)
    (hu : 1/2 < u) (hu1 : u < 1)
    (hwl : 1-u ≤ waitPop s (1+Real.exp (-s)) u t)
    (hwu : waitPop s (1+Real.exp (-s)) u t ≤ u) :
    recordTotalRemoval s u t n ((r:ℂ) • qubitDensity u) =
      r*(n:ℝ)*(densityEntropy (qubitDensity (waitPop s (1+Real.exp (-s)) u t))-
         densityEntropy (qubitDensity u)) := by
  induction n generalizing r with
  | zero => simp [recordTotalRemoval]
  | succ n ih =>
    rw [recordTotalRemoval,recordedRemoval_scaled s u t r hu hu1 hwl hwu,
      recordedOutcome_scaled s u t r false hu hu1 hwl hwu,
      recordedOutcome_scaled s u t r true hu hu1 hwl hwu,ih,ih]
    simp [outcomeWeight]
    ring

/-- Every fixed positive cycle count has exact mean heat and removal rates
independent of the count, for every sufficiently short wait. -/
theorem repeated_cycle_rates (s u : ℝ) (n : ℕ) (hn : 0 < n)
    (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      recordMass s u t n (qubitDensity u) = 1 ∧
      recordHeat s u t n (qubitDensity u)/((n:ℝ)*t) =
        cycleHeat s (1+Real.exp (-s)) u t/t ∧
      recordTotalRemoval s u t n (qubitDensity u)/((n:ℝ)*t) =
        (densityEntropy (qubitDensity (waitPop s (1+Real.exp (-s)) u t))-
         densityEntropy (qubitDensity u))/t := by
  filter_upwards [wait_feedback_admissible hs (show 0 ≤ 1+Real.exp (-s) by positivity) hu,
    self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht ht0
  have hmass := all_record_mass s u t 1 n hu hu1 ht.1 ht.2
  have hheat := all_record_heat s u t 1 n hu hu1 ht.1 ht.2
  have hrem := all_record_removal s u t 1 n hu hu1 ht.1 ht.2
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.ofReal_one,one_smul,one_mul] at hmass hheat hrem
  refine ⟨hmass,?_,?_⟩
  · rw [hheat]; field_simp
  · rw [hrem]; field_simp

theorem pairedDissipator_scale_state (s : ℝ) (K ρ : QubitMatrix) (r : ℝ) :
    pairedDissipator s K ((r:ℂ) • ρ)=(r:ℂ) • pairedDissipator s K ρ := by
  have hs (B : QubitMatrix) : dissipator B ((r:ℂ) • ρ)=(r:ℂ) • dissipator B ρ := by
    unfold dissipator
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add]
    rw [smul_comm (1/2:ℂ),smul_sub]
  unfold pairedDissipator
  rw [hs,hs,smul_comm (Real.exp (-s):ℝ),smul_add]

theorem recordedWait_literal_ode (s u t r : ℝ) :
    HasDerivAt (fun z => recordedWait s z ((r:ℂ) • qubitDensity u))
      (pairedDissipator s qubitJump (recordedWait s t ((r:ℂ) • qubitDensity u))) t := by
  rw [recordedWait_scaled,pairedDissipator_scale_state]
  exact recordedWait_physical_deriv s u t r

theorem repeated_cycle_rates_uniform (s u : ℝ)
    (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n →
      recordHeat s u t n (qubitDensity u)/((n:ℝ)*t) =
        cycleHeat s (1+Real.exp (-s)) u t/t ∧
      recordTotalRemoval s u t n (qubitDensity u)/((n:ℝ)*t) =
        (densityEntropy (qubitDensity (waitPop s (1+Real.exp (-s)) u t))-
          densityEntropy (qubitDensity u))/t := by
  filter_upwards [wait_feedback_admissible hs (show 0 ≤ 1+Real.exp (-s) by positivity) hu,
    self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht ht0 n hn
  have hheat := all_record_heat s u t 1 n hu hu1 ht.1 ht.2
  have hrem := all_record_removal s u t 1 n hu hu1 ht.1 ht.2
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.ofReal_one,one_smul,one_mul] at hheat hrem
  constructor
  · rw [hheat]; field_simp
  · rw [hrem]; field_simp

theorem repeated_cycle_limit (s u : ℝ) (n : ℝ → ℕ)
    (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1)
    (hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < n t) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    Tendsto (fun t => recordHeat s u t (n t) (qubitDensity u)/((n t:ℝ)*t)) (𝓝[>] 0) (𝓝 (Γ*q s u)) ∧
    Tendsto (fun t => recordTotalRemoval s u t (n t) (qubitDensity u)/((n t:ℝ)*t)) (𝓝[>] 0) (𝓝 (Γ*i s u)) := by
  have hh := qubit_cycle_rates s u (by linarith) hu1
  dsimp at hh ⊢
  rw [qubit_budget_norm] at hh ⊢
  constructor
  · apply hh.2.congr'
    filter_upwards [repeated_cycle_rates_uniform s u hs hu hu1,hn] with t ht hnt
    exact (ht (n t) hnt).1.symm
  · apply hh.1.congr'
    filter_upwards [repeated_cycle_rates_uniform s u hs hu hu1,hn] with t ht hnt
    exact (ht (n t) hnt).2.symm

end HeatCeiling
#print axioms HeatCeiling.recordedWait_physical_deriv
#print axioms HeatCeiling.recordedOutcome_scaled
#print axioms HeatCeiling.all_record_states
#print axioms HeatCeiling.all_record_masses_nonneg
#print axioms HeatCeiling.all_record_mass
#print axioms HeatCeiling.all_record_heat

#print axioms HeatCeiling.recordEntropyMass_scaled
#print axioms HeatCeiling.all_record_removal
#print axioms HeatCeiling.repeated_cycle_rates

#print axioms HeatCeiling.recordedWait_literal_ode
#print axioms HeatCeiling.repeated_cycle_rates_uniform
#print axioms HeatCeiling.repeated_cycle_limit

end

/-! Source module: AdaptiveEntropyLedger -/
noncomputable section
open Set
open scoped BigOperators
namespace HeatCeiling
variable {α : Type*} [Fintype α]

/-- The mean entropy of the current level of the finite record tree. -/
def levelEntropy (p : ℕ → α → ℝ) (S : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*S n x

/-- Expected continuous entropy change at one level. -/
def levelContinuous (p : ℕ → α → ℝ) (S₀ S₁ : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*(S₁ n x-S₀ n x)

/-- Entropy removed by the record-conditioned operation, using its literal
expected post-operation entropy rather than an outcome-entropy surrogate. -/
def levelRemoved (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*(S₁ n x-∑ y,T n x y*S₀ (n+1) y)

theorem level_entropy_ledger (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ : ℕ → α → ℝ) (n : ℕ)
    (hp : ∀ y, p (n+1) y=∑ x,p n x*T n x y) :
    levelContinuous p S₀ S₁ n =
    levelRemoved p T S₀ S₁ n + levelEntropy p S₀ (n+1)-levelEntropy p S₀ n := by
  have hprod : (∑ x,p n x*(∑ y,T n x y*S₀ (n+1) y)) =
      levelEntropy p S₀ (n+1) := by
    unfold levelEntropy
    simp_rw [hp,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  unfold levelContinuous levelRemoved levelEntropy
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  unfold levelEntropy at hprod
  linarith

/-- The finite adaptive entropy ledger telescopes from the initial to the
final level, for arbitrary finite record probabilities and history-dependent
transition kernels. This proves the ledger premise used in the frontier
assembly; no assumed reset entropy drop. -/
theorem adaptive_entropy_ledger (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ : ℕ → α → ℝ) (N : ℕ)
    (hp : ∀ n<N, ∀ y, p (n+1) y=∑ x,p n x*T n x y) :
    (∑ n ∈ Finset.range N,levelContinuous p S₀ S₁ n) =
      (∑ n ∈ Finset.range N,levelRemoved p T S₀ S₁ n) +
      levelEntropy p S₀ N-levelEntropy p S₀ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,
      ih (fun n hn => hp n (hn.trans (Nat.lt_succ_self N))),
      level_entropy_ledger p T S₀ S₁ N (hp N (Nat.lt_succ_self N))]
    ring

theorem level_total_mass (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ) (N : ℕ)
    (hp : ∀ n<N, ∀ y, p (n+1) y=∑ x,p n x*T n x y)
    (hT : ∀ n<N, ∀ x, ∑ y,T n x y=1)
    (h₀ : ∑ x,p 0 x=1) :
    ∑ x,p N x=1 := by
  induction N with
  | zero => exact h₀
  | succ N ih =>
    simp_rw [hp N (Nat.lt_succ_self N)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hT N (Nat.lt_succ_self N),mul_one]
    exact ih (fun n hn => hp n (hn.trans (Nat.lt_succ_self N)))
      (fun n hn => hT n (hn.trans (Nat.lt_succ_self N)))

/-- A finite synchronized record tree, with each node carrying its own
physical segment entropy change and heat integral. The exact conditional
entropy-removal ledger and mass normalization are derived, not premises.
The segment inequalities are explicit obligations discharged by the full-rank
physical integrated frontier in the preceding proof package. -/
theorem adaptive_frontier_ledger (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ Q : ℕ → α → ℝ) (duration : ℕ → ℝ) (N : ℕ)
    {Γ τ Y m : ℝ} (hY : 0 < Y) (hΓ : 0 < Γ) (hτ : 0 < τ)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m=0)
    (hp : ∀ n≤N, ∀ x, 0 ≤ p n x)
    (hflow : ∀ n<N, ∀ y, p (n+1) y=∑ x,p n x*T n x y)
    (hT : ∀ n<N, ∀ x, ∑ y,T n x y=1)
    (h₀ : ∑ x,p 0 x=1)
    (hclock : ∑ n ∈ Finset.range N,duration n = τ)
    (hfloor : ∀ n<N, ∀ x, Γ*duration n*i Y m ≤ S₁ n x-S₀ n x)
    (hsupport : ∀ n<N, ∀ x w, w ∈ Ioo (0:ℝ) 1 → 0 < D (f Y) w →
      Q n x-(Y/D (f Y) w)*(S₁ n x-S₀ n x) ≤ Γ*duration n*h Y w (Y/D (f Y) w)) :
    ∃ v ∈ Ico m 1,
      i Y v = ((∑ n ∈ Finset.range N,levelRemoved p T S₀ S₁ n)+
        levelEntropy p S₀ N-levelEntropy p S₀ 0)/(Γ*τ) ∧
      (∑ n ∈ Finset.range N, ∑ x,p n x*Q n x) ≤ Γ*τ*q Y v := by
  have hmass : ∀ n<N, ∑ x,p n x=1 := by
    intro n hn
    exact level_total_mass p T n (fun k hk => hflow k (hk.trans hn))
      (fun k hk => hT k (hk.trans hn)) h₀
  have hledger := adaptive_entropy_ledger p T S₀ S₁ N hflow
  have hfloor' : Γ*τ*i Y m ≤
    (∑ n ∈ Finset.range N,levelRemoved p T S₀ S₁ n)+levelEntropy p S₀ N-levelEntropy p S₀ 0 := by
    rw [← hledger,← hclock,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    have hn' := Finset.mem_range.mp hn
    unfold levelContinuous
    calc
      _ = ∑ x,p n x*(Γ*duration n*i Y m) := by rw [← Finset.sum_mul,hmass n hn',one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfloor n hn' x) (hp n hn'.le x)
  apply finite_frontier_from_support hY (mul_pos hΓ hτ) hm hd hfloor'
  intro w hw hD
  rw [← hledger,← hclock]
  let lam := Y/D (f Y) w
  change _ - lam*(∑ n ∈ Finset.range N,levelContinuous p S₀ S₁ n) ≤ _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  unfold levelContinuous
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ = ∑ x,p n x*(Q n x-lam*(S₁ n x-S₀ n x)) := by
      apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ ∑ x,p n x*(Γ*duration n*h Y w lam) := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hsupport n hn' x w hw hD) (hp n hn'.le x)
    _ = _ := by rw [← Finset.sum_mul,hmass n hn',one_mul]

theorem adaptive_second_law_ledger (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ Q : ℕ → α → ℝ) (N : ℕ)
    (hp : ∀ n<N,∀ x,0 ≤ p n x)
    (hflow : ∀ n<N, ∀ y, p (n+1) y=∑ x,p n x*T n x y)
    (hsecond : ∀ n<N,∀ x,S₀ n x-S₁ n x ≤ Q n x) :
    levelEntropy p S₀ 0-levelEntropy p S₀ N-
      (∑ n ∈ Finset.range N,levelRemoved p T S₀ S₁ n) ≤
      ∑ n ∈ Finset.range N, ∑ x,p n x*Q n x := by
  have hledger := adaptive_entropy_ledger p T S₀ S₁ N hflow
  have hbound : -(∑ n ∈ Finset.range N,levelContinuous p S₀ S₁ n) ≤
      ∑ n ∈ Finset.range N, ∑ x,p n x*Q n x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro n hn
    unfold levelContinuous
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hh := mul_le_mul_of_nonneg_left (hsecond n (Finset.mem_range.mp hn) x) (hp n (Finset.mem_range.mp hn) x)
    linarith
  linarith

end HeatCeiling
#print axioms HeatCeiling.level_entropy_ledger
#print axioms HeatCeiling.adaptive_entropy_ledger

#print axioms HeatCeiling.level_total_mass
#print axioms HeatCeiling.adaptive_frontier_ledger

#print axioms HeatCeiling.adaptive_second_law_ledger

end

/-! Source module: ThermalSecondLaw -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

theorem pair_entropy_production_nonneg (s a b w : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    0 ≤ s*current s a b w+current s a b w*Real.log (b/a) := by
  let c := Real.exp (-s)*a
  have hc : 0 < c := by unfold c; positivity
  have hr : Real.log (b/c)=s+Real.log (b/a) := by
    rw [Real.log_div hb.ne' hc.ne',Real.log_div hb.ne' ha.ne']
    unfold c
    rw [Real.log_mul (Real.exp_pos _).ne' ha.ne',Real.log_exp]
    ring
  have hn : 0 ≤ (b-c)*Real.log (b/c) := by
    by_cases h : c ≤ b
    · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((le_div_iff₀ hc).mpr (by simpa using h)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))
        (Real.log_nonpos (div_nonneg hb.le hc.le) ((div_le_one hc).mpr (le_of_not_ge h)))
  have hh : s*current s a b w+current s a b w*Real.log (b/a)=w*((b-c)*Real.log (b/c)) := by
    rw [hr]; unfold current c; ring
  rw [hh]
  exact mul_nonneg hw hn

omit [DecidableEq ι] in
theorem spectral_second_law (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ)
    (hp : ∀ j,0 < p j) :
    0 ≤ spectralHeat s K p+spectralEntropy s K p := by
  unfold spectralHeat spectralEntropy
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun j _ => pair_entropy_production_nonneg _ _ _ _ (hp _) (hp _) (Complex.normSq_nonneg _)

theorem actual_thermal_second_law (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (hp : ∀ j,0 < hA.eigenvalues j) :
    0 ≤ heatRate s K A+thermalEntropyRate s K A := by
  rw [actual_heat_eq_spectral A hA,thermal_entropy_eq_spectral A hA s K hp]
  exact spectral_second_law _ _ _ hp

theorem physical_second_law (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (L : ν → Matrix ι ι ℂ) (hL : unitalBalance L)
    (hU : IsOpen U) {a b M t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (hVel : V t = physicalVelocity s K H (A t) + neutralVelocity L (A t)) :
    HasDerivAt (fun z => densityEntropy (A z)) (entropyRate A V t) t ∧
    0 ≤ heatRate s K (A t)+entropyRate A V t := by
  have hAt := hA t ht
  have hp : ∀ j,0 < hAt.eigenvalues j := by
    intro j
    exact ha.trans_le (hspec t ht (hAt.eigenvalues_mem_spectrum_real j)).1
  have hVtr : (V t).trace=0 := by
    rw [hVel,Matrix.trace_add,physicalVelocity_trace_zero,neutral_trace_zero,add_zero]
  refine ⟨physical_entropy_derivative A V U hU ha hab ht hA hspec hAV hM hV hVtr,?_⟩
  have hJ : thermalEntropyRate s K (A t) ≤ entropyRate A V t := by
    rw [thermal_entropy_eq_spectral (A t) hAt s K hp]
    unfold entropyRate
    rw [hVel,mul_add,Matrix.trace_add,Complex.add_re,neg_add,
      actual_entropy_velocity_eq_spectral (A t) hAt s K H hp]
    linarith [actual_neutral_entropy_nonneg (A t) hAt L hL hp]
  linarith [actual_thermal_second_law (A t) hAt s K hp]

theorem physical_integrated_second_law (A V : ℝ → Matrix ι ι ℂ) (U : Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (L : ℝ → ν → Matrix ι ι ℂ) (hL : ∀ t, unitalBalance (L t))
    (hU : IsOpen U) {a b M t₀ t₁ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t₀ ≤ t₁) (hUtime : Icc t₀ t₁ ⊆ U)
    (hA : ∀ z ∈ U, (A z).IsHermitian)
    (hspec : ∀ z ∈ U, spectrum ℝ (A z) ⊆ Icc a b)
    (hAV : ∀ z ∈ U, HasDerivAt A (V z) z)
    (hM : 0 ≤ M) (hV : ∀ z ∈ U, ‖V z‖ ≤ M)
    (hVel : ∀ t ∈ Icc t₀ t₁, V t = physicalVelocity s K (H t) (A t) + neutralVelocity (L t) (A t))
    (hJ : IntervalIntegrable (entropyRate A V) volume t₀ t₁)
    (hQ : IntervalIntegrable (fun t => heatRate s K (A t)) volume t₀ t₁) :
    densityEntropy (A t₀)-densityEntropy (A t₁) ≤ ∫ t in t₀..t₁, heatRate s K (A t) := by
  have hh (t : ℝ) (ht' : t ∈ Icc t₀ t₁) := physical_second_law A V U s K (H t) (L t) (hL t)
    hU ha hab (hUtime ht') hA hspec hAV hM hV (hVel t ht')
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' => (hh t (by simpa [uIcc_of_le ht] using ht')).1) hJ
  have hii := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c:=(0:ℝ))) (hQ.add hJ)
    (fun t ht' => (hh t ht').2)
  rw [intervalIntegral.integral_add hQ hJ,intervalIntegral.integral_const,hft] at hii
  simp at hii
  linarith

end HeatCeiling
#print axioms HeatCeiling.actual_thermal_second_law
#print axioms HeatCeiling.physical_second_law
#print axioms HeatCeiling.physical_integrated_second_law

end

/-! Source module: PurificationLimit -/
noncomputable section
open Set Filter
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling

def purificationKappa (Y : ℝ) : ℝ :=
  sSup ((fun u => -i Y u) '' Ioo (0:ℝ) 1)

theorem kappa_eq_minimum {Y m : ℝ} (hY : 0 < Y)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m=0) :
    purificationKappa Y = -i Y m := by
  have hm' : m ∈ Ioo (0:ℝ) 1 := ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩
  have hmem : -i Y m ∈ ((fun u => -i Y u) '' Ioo (0:ℝ) 1) := ⟨m,hm',rfl⟩
  have hu : ∀ x ∈ ((fun u => -i Y u) '' Ioo (0:ℝ) 1), x ≤ -i Y m := by
    rintro x ⟨u,hu,rfl⟩
    exact neg_le_neg (i_minimum hY hm hd hu)
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hu) (le_csSup ⟨_,hu⟩ hmem)

theorem kappa_mono_positive {Y Z : ℝ} (hY : 0 < Y) (hYZ : Y ≤ Z) :
    purificationKappa Y ≤ purificationKappa Z := by
  have hZ := hY.trans_le hYZ
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  obtain ⟨n,hn,he⟩ := minimizer_exists hZ
  rw [kappa_eq_minimum hY hm hd,kappa_eq_minimum hZ hn he]
  have hL : L m ≤ 0 := by
    unfold L
    apply Real.log_nonpos (div_nonneg ((f_pos Y).trans hm.1).le (by linarith [hm.2]))
    exact (div_le_one (by linarith [hm.2])).mpr (by linarith [hm.2])
  have hcomp : i Z m ≤ i Y m := mul_le_mul_of_nonpos_right (by linarith [f_antitone hYZ]) hL
  exact neg_le_neg ((i_minimum hZ hn he ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩).trans hcomp)

theorem lambert_root_exists : ∃! v : ℝ, 0 < v ∧ v < 1 ∧ Real.log v = -1-v := by
  let g := fun v : ℝ => Real.log v+1+v
  have ha : 0 < Real.exp (-2) := Real.exp_pos _
  have hb : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hct : ContinuousOn g (Icc (Real.exp (-2)) 1) := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    exact (((Real.continuousAt_log hx0.ne').add continuousAt_const).add continuousAt_id).continuousWithinAt
  have hgl : g (Real.exp (-2)) < 0 := by
    unfold g
    rw [Real.log_exp]
    linarith
  have hgr : 0 < g 1 := by simp [g]
  obtain ⟨v,hv,hgv⟩ := intermediate_value_Icc hb.le hct (show (0:ℝ) ∈ Icc (g (Real.exp (-2))) (g 1) from ⟨hgl.le,hgr.le⟩)
  have hv0 := ha.trans_le hv.1
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h => by rw [h] at hgv; exact hgr.ne' hgv
  refine ⟨v,⟨hv0,hv1,?_⟩,?_⟩
  · unfold g at hgv; linarith
  · intro w hw
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with h|h
    · linarith [Real.log_lt_log hw.1 h]
    · linarith [Real.log_lt_log hv0 h]

theorem f_tendsto_zero : Tendsto f atTop (𝓝 0) := by
  unfold f
  have hden : Tendsto (fun Y => 1+Real.exp Y) atTop atTop :=
    tendsto_atTop.2 fun a => by
      filter_upwards [tendsto_atTop.1 Real.tendsto_exp_atTop a] with Y hY
      linarith
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hden

theorem kappa_limit {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (hve : Real.log v = -1-v) :
    Tendsto purificationKappa atTop (𝓝 v) := by
  let u := v/(1+v)
  have hu : u ∈ Ioo (0:ℝ) 1 := by
    unfold u
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hratio : u/(1-u)=v := by
    unfold u
    field_simp
    ring
  have hlog : L u=Real.log v := by unfold L; rw [hratio]
  have heq : -u*L u=v := by
    rw [hlog,hve]
    unfold u
    field_simp
    ring
  have hlo : Tendsto (fun Y => -i Y u) atTop (𝓝 v) := by
    unfold i
    have hh := (((tendsto_const_nhds (x:=u)).sub f_tendsto_zero).mul (tendsto_const_nhds (x:=L u))).neg
    simpa [← neg_mul,heq] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
    obtain ⟨m,hm,hd⟩ := minimizer_exists hY
    rw [kappa_eq_minimum hY hm hd]
    exact neg_le_neg (i_minimum hY hm hd hu)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
    obtain ⟨m,hm,hd⟩ := minimizer_exists hY
    rw [kappa_eq_minimum hY hm hd]
    linarith [purification_universal hY.le ((f_pos Y).trans hm.1) (show m < 1 by linarith [hm.2]) hv hve]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem physical_purification_ceiling (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) {Y : ℝ} (hY : 0 < Y)
    (htr : A.trace=1) (hp : ∀ j, 0 < hA.eigenvalues j)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    -purificationKappa Y*‖bathBudgetMatrix s K‖ ≤ thermalEntropyRate s K A := by
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  rw [kappa_eq_minimum hY hm hd,neg_neg,thermal_entropy_eq_spectral A hA s K hp,mul_comm]
  have htC := cfc_trace_eq_spectral A hA (id : ℝ → ℝ)
  rw [cfc_id ℝ A hA.isSelfAdjoint,htr] at htC
  have hr := congrArg Complex.re htC
  have hpsum : ∑ j,hA.eigenvalues j = 1 := by simpa [Complex.re_sum] using hr.symm
  have hh := spectral_entropy_floor s (eigJump A hA K) hA.eigenvalues hY hm hd hp hpsum hs hsY
  unfold eigJump at hh
  rw [budget_basis hA.eigenvectorUnitary,basisMap_norm] at hh
  exact hh

theorem physical_purification_attained {Y : ℝ} (hY : 0 < Y) :
    ∃ u ∈ Ioo (0:ℝ) 1, let Γ := ‖bathBudgetMatrix (fun _ : Unit => Y) qubitBath‖
      (qubitDensity u).PosDef ∧ (qubitDensity u).trace=1 ∧
      HasDerivAt (fun t => qubitDensity (waitPop Y Γ u t))
        (pairedDissipator Y qubitJump (qubitDensity u)) 0 ∧
      HasDerivAt (fun t => densityEntropy (qubitDensity (waitPop Y Γ u t)))
        (-purificationKappa Y*Γ) 0 := by
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  have hm' : m ∈ Ioo (0:ℝ) 1 := ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩
  obtain ⟨hpos,htr,_,hv,hs⟩ := qubit_actual_frontier Y m hm'.1 hm'.2
  refine ⟨m,hm',hpos,htr,hv,?_⟩
  rw [kappa_eq_minimum hY hm hd,neg_neg,mul_comm]
  exact hs

end HeatCeiling
#print axioms HeatCeiling.kappa_eq_minimum
#print axioms HeatCeiling.kappa_mono_positive
#print axioms HeatCeiling.lambert_root_exists
#print axioms HeatCeiling.f_tendsto_zero
#print axioms HeatCeiling.kappa_limit

#print axioms HeatCeiling.physical_purification_ceiling
#print axioms HeatCeiling.physical_purification_attained

end

/-! Source module: AdaptivePhysicalFrontier -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν α : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

/-- For a finite sequence of synchronized physical time intervals, each
conditioned node is a literal thermal-Lindblad state path. The classical
probability-flow kernel can describe any operation between intervals: net
entropy removed is its actual expected pre/post entropy difference. Thus
no quantum entropy-drop inequality or physical transition map is assumed
to derive the heat frontier in terms of actual entropy removed. -/
theorem adaptive_physical_heat_frontier
    (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ) (duration : ℕ → ℝ) (N : ℕ)
    (A V : ℕ → α → ℝ → Matrix ι ι ℂ) (U : ℕ → α → Set ℝ)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (H : ℕ → α → ℝ → Matrix ι ι ℂ)
    (L : ℕ → α → ℝ → ν → Matrix ι ι ℂ)
    (hL : ∀ n x t, unitalBalance (L n x t))
    {a b M τ Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hY : 0 < Y) (hΓ : 0 < ‖bathBudgetMatrix s K‖) (hτ : 0 < τ)
    (hs : ∀ k,0 ≤ s k) (hsY : ∀ k,s k ≤ Y)
    (hp : ∀ n≤N, ∀ x,0 ≤ p n x)
    (hflow : ∀ n<N,∀ y,p (n+1) y=∑ x,p n x*T n x y)
    (hT : ∀ n<N,∀ x,∑ y,T n x y=1) (h₀ : ∑ x,p 0 x=1)
    (hduration : ∀ n<N,0 < duration n)
    (hclock : ∑ n ∈ Finset.range N,duration n=τ)
    (hU : ∀ n x,IsOpen (U n x))
    (hUtime : ∀ n<N,∀ x,Icc 0 (duration n) ⊆ U n x)
    (hA : ∀ n x z,z ∈ U n x →(A n x z).IsHermitian)
    (hspec : ∀ n x z,z ∈ U n x →spectrum ℝ (A n x z) ⊆ Icc a b)
    (hAV : ∀ n x z,z ∈ U n x →HasDerivAt (A n x) (V n x z) z)
    (hV : ∀ n x z,z ∈ U n x →‖V n x z‖ ≤ M)
    (htr : ∀ n<N,∀ x t,t ∈ Icc 0 (duration n) →(A n x t).trace=1)
    (hVel : ∀ n<N,∀ x t,t ∈ Icc 0 (duration n) → V n x t =
      physicalVelocity s K (H n x t) (A n x t)+neutralVelocity (L n x t) (A n x t))
    (hJ : ∀ n<N,∀ x,IntervalIntegrable (entropyRate (A n x) (V n x)) volume 0 (duration n))
    (hQ : ∀ n<N,∀ x,IntervalIntegrable (fun t => heatRate s K (A n x t)) volume 0 (duration n)) :
    let Γ := ‖bathBudgetMatrix s K‖
    let S₀ := fun n x => densityEntropy (A n x 0)
    let S₁ := fun n x => densityEntropy (A n x (duration n))
    let I := ∑ n ∈ Finset.range N,levelRemoved p T S₀ S₁ n
    let Q := ∑ n ∈ Finset.range N,∑ x,p n x*(∫ t in 0..(duration n),heatRate s K (A n x t))
    ∃ m v : ℝ, m ∈ Ioo (f Y) (1/2) ∧ D (f Y) m=0 ∧ v ∈ Ico m 1 ∧
      i Y v = (I+levelEntropy p S₀ N-levelEntropy p S₀ 0)/(Γ*τ) ∧
      levelEntropy p S₀ 0-levelEntropy p S₀ N-I ≤ Q ∧ Q ≤ Γ*τ*q Y v := by
  dsimp
  obtain ⟨m,hm,hd⟩ := minimizer_exists hY
  let S₀ := fun n x => densityEntropy (A n x 0)
  let S₁ := fun n x => densityEntropy (A n x (duration n))
  let Q := fun n x => ∫ t in 0..(duration n),heatRate s K (A n x t)
  have hfloor : ∀ n<N,∀ x,‖bathBudgetMatrix s K‖*duration n*i Y m ≤ S₁ n x-S₀ n x := by
    intro n hn x
    obtain ⟨m',v,hm',hd',hv,he,hq⟩ := physical_integrated_frontier_time_neutral (A n x) (V n x) (U n x)
      s K (H n x) (L n x) (hL n x) (hU n x) ha hab (hduration n hn) (hUtime n hn x)
      (hA n x) (hspec n x) (hAV n x) hM (hV n x) (htr n hn x) (hVel n hn x)
      (hJ n hn x) (hQ n hn x) hY hΓ hs hsY
    have hmm : m=m' := (D_strictMono hY).injOn
      (show m ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm.1,by linarith [hm.2]⟩)
      (show m' ∈ Ioo (0:ℝ) 1 from ⟨(f_pos Y).trans hm'.1,by linarith [hm'.2]⟩)
      (hd.trans hd'.symm)
    subst m'
    have hmono := (i_right_strictMono hY hm hd).monotoneOn
      (show m ∈ Ico m 1 from ⟨le_rfl,by linarith [hm.2]⟩) hv hv.1
    rw [he,sub_zero] at hmono
    have hh := (le_div_iff₀ (mul_pos hΓ (hduration n hn))).mp hmono
    unfold S₀ S₁
    linarith
  have hsup : ∀ n<N,∀ x w,w ∈ Ioo (0:ℝ) 1 → 0 < D (f Y) w →
    Q n x-(Y/D (f Y) w)*(S₁ n x-S₀ n x) ≤
       ‖bathBudgetMatrix s K‖*duration n*h Y w (Y/D (f Y) w) := by
    intro n hn x w hw hD
    have hh := physical_integrated_support_time_neutral (A n x) (V n x) (U n x)
      s K (H n x) (L n x) (hL n x) (hU n x) ha hab (hduration n hn).le (hUtime n hn x)
      (hA n x) (hspec n x) (hAV n x) hM (hV n x) (htr n hn x) (hVel n hn x)
      (hJ n hn x) (hQ n hn x) hY hw hD hs hsY
    simpa [Q,S₀,S₁] using hh
  obtain ⟨v,hv,he,hq⟩ := adaptive_frontier_ledger p T S₀ S₁ Q duration N hY hΓ hτ hm hd hp hflow hT h₀ hclock hfloor hsup
  have hlower := adaptive_second_law_ledger p T S₀ S₁ Q N (fun n hn x => hp n hn.le x) hflow (fun n hn x =>
    physical_integrated_second_law (A n x) (V n x) (U n x) s K (H n x) (L n x) (hL n x)
      (hU n x) ha hab (hduration n hn).le (hUtime n hn x) (hA n x) (hspec n x) (hAV n x)
      hM (hV n x) (hVel n hn x) (hJ n hn x) (hQ n hn x))
  exact ⟨m,v,hm,hd,hv,he,hlower,hq⟩

end HeatCeiling
#print axioms HeatCeiling.adaptive_physical_heat_frontier

end

/-! Source module: MatrixEntropyDiagonal -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shannon {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ i,Real.negMulLog (p i)

theorem entropy_spectral_shannon (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    densityEntropy A = shannon hA.eigenvalues := by
  unfold densityEntropy shannon Real.negMulLog
  rw [cfc_trace_eq_spectral A hA]
  simp only [Complex.re_sum,Complex.ofReal_re]

theorem unitary_row_mass (U : unitary (Matrix ι ι ℂ)) (i : ι) :
    ∑ j,Complex.normSq ((U:Matrix ι ι ℂ) i j) = 1 := by
  have hh := congrArg (fun X : Matrix ι ι ℂ => (X i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj,Complex.re_sum] using hh

theorem unitary_col_mass (U : unitary (Matrix ι ι ℂ)) (j : ι) :
    ∑ i,Complex.normSq ((U:Matrix ι ι ℂ) i j) = 1 := by
  have hh := congrArg (fun X : Matrix ι ι ℂ => (X j j).re) (Unitary.coe_star_mul_self U)
  change (((U:Matrix ι ι ℂ)ᴴ*(U:Matrix ι ι ℂ)) j j).re = ((1:Matrix ι ι ℂ) j j).re at hh
  rw [gram_diag_re] at hh
  simpa using hh

theorem spectral_diag_probability (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (i : ι) :
    (A i i).re = ∑ j,Complex.normSq ((hA.eigenvectorUnitary:Matrix ι ι ℂ) i j)*hA.eigenvalues j := by
  nth_rw 1 [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((star hA.eigenvectorUnitary : Matrix ι ι ℂ) j i) =
      star ((hA.eigenvectorUnitary : Matrix ι ι ℂ) i j) from rfl]
  change (((hA.eigenvectorUnitary : Matrix ι ι ℂ) i j)*(hA.eigenvalues j:ℂ)*
      star ((hA.eigenvectorUnitary : Matrix ι ι ℂ) i j)).re = _
  rw [mul_right_comm,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

/-- Actual finite-dimensional PSD quantum entropy is at most the Shannon
entropy of the diagonal in any specified orthonormal basis. Singular
states are included: concavity of -x log x on [0,∞) includes x=0. -/
theorem entropy_le_diagonal (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    densityEntropy A ≤ shannon (fun i => (A i i).re) := by
  rw [entropy_spectral_shannon A hA.isHermitian]
  unfold shannon
  let U := hA.isHermitian.eigenvectorUnitary
  let eigs := hA.isHermitian.eigenvalues
  calc
    _ = ∑ i,∑ j,Complex.normSq ((U:Matrix ι ι ℂ) i j)*Real.negMulLog (eigs j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul,unitary_col_mass,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro i _
      change _ ≤ Real.negMulLog ((A i i).re)
      rw [spectral_diag_probability A hA.isHermitian i]
      simpa only [smul_eq_mul] using (Real.concaveOn_negMulLog.le_map_sum
        (w:=fun j => Complex.normSq ((U:Matrix ι ι ℂ) i j)) (p:=eigs) (t:=Finset.univ)
        (fun j _ => Complex.normSq_nonneg _) (unitary_row_mass U i) (fun j _ => hA.eigenvalues_nonneg j))

theorem density_entropy_nonnegative (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htr : A.trace=1) :
    0 ≤ densityEntropy A := by
  rw [entropy_spectral_shannon A hA.isHermitian]
  have hc := cfc_trace_eq_spectral A hA.isHermitian (id : ℝ → ℝ)
  rw [cfc_id ℝ A hA.isHermitian.isSelfAdjoint,htr] at hc
  have hsum : ∑ i,hA.isHermitian.eigenvalues i=1 := by
    simpa [Complex.re_sum] using (congrArg Complex.re hc).symm
  unfold shannon
  exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hA.eigenvalues_nonneg i)
    (by rw [← hsum]; exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))

theorem shannon_le_log_card {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ i,0 ≤ p i) (hpsum : ∑ i,p i=1) :
    shannon p ≤ Real.log (Fintype.card α : ℝ) := by
  classical
  have hcard : 0 < Fintype.card α := by
    by_contra! h
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hpsum
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hh := Real.concaveOn_negMulLog.le_map_sum
    (w:=fun _ : α => 1/(Fintype.card α:ℝ)) (p:=p) (t:=Finset.univ)
    (fun i _ => by positivity) (by simp [hn.ne']) (fun i _ => hp i)
  simp only [smul_eq_mul,← Finset.mul_sum,hpsum,mul_one] at hh
  unfold shannon
  have he : Real.negMulLog (1/(Fintype.card α:ℝ)) = Real.log (Fintype.card α:ℝ)/(Fintype.card α:ℝ) := by
    unfold Real.negMulLog
    rw [one_div,Real.log_inv]
    ring
  rw [he,one_div,inv_mul_eq_div] at hh
  exact (div_le_div_iff_of_pos_right hn).mp hh

theorem density_entropy_le_log_card (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htr : A.trace=1) :
    densityEntropy A ≤ Real.log (Fintype.card ι : ℝ) := by
  rw [entropy_spectral_shannon A hA.isHermitian]
  have hc := cfc_trace_eq_spectral A hA.isHermitian (id : ℝ → ℝ)
  rw [cfc_id ℝ A hA.isHermitian.isSelfAdjoint,htr] at hc
  have hsum : ∑ i,hA.isHermitian.eigenvalues i=1 := by
    simpa [Complex.re_sum] using (congrArg Complex.re hc).symm
  exact shannon_le_log_card _ hA.eigenvalues_nonneg hsum

end HeatCeiling

#print axioms HeatCeiling.entropy_le_diagonal
#print axioms HeatCeiling.density_entropy_nonnegative
#print axioms HeatCeiling.shannon_le_log_card
#print axioms HeatCeiling.density_entropy_le_log_card

end

/-! Source module: ClassicalEntropyJoint -/
noncomputable section
open scoped BigOperators
namespace HeatCeiling
variable {α β : Type*} [Fintype α] [Fintype β]

def rowMarginal (p : α → β → ℝ) (i : α) : ℝ := ∑ j,p i j
def colMarginal (p : α → β → ℝ) (j : β) : ℝ := ∑ i,p i j

theorem cross_entropy_bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupp : 0 < p → 0 < q) :
    Real.negMulLog p ≤ -p*Real.log q+(q-p) := by
  by_cases hp0 : p=0
  · simp [hp0,hq]
  · have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq' := hsupp hp'
    have h := Real.log_le_sub_one_of_pos (div_pos hq' hp')
    rw [Real.log_div hq'.ne' hp'.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hp
    have he : p*(q/p-1)=q-p := by field_simp
    rw [he] at hh
    unfold Real.negMulLog
    nlinarith

theorem joint_entropy_subadditive (p : α → β → ℝ) (hp : ∀ i j,0 ≤ p i j)
    (hsum : ∑ i,∑ j,p i j=1) :
    shannon (fun ij : α × β => p ij.1 ij.2) ≤ shannon (rowMarginal p)+shannon (colMarginal p) := by
  classical
  have hr (i : α) : 0 ≤ rowMarginal p i := Finset.sum_nonneg fun j _ => hp i j
  have hc (j : β) : 0 ≤ colMarginal p j := Finset.sum_nonneg fun i _ => hp i j
  have hp_row (i : α) (j : β) : p i j ≤ rowMarginal p i :=
    Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j)
  have hp_col (i : α) (j : β) : p i j ≤ colMarginal p j :=
    Finset.single_le_sum (fun k _ => hp k j) (Finset.mem_univ i)
  have hsumr : ∑ i,rowMarginal p i=1 := hsum
  have hsumc : ∑ j,colMarginal p j=1 := Finset.sum_comm.trans hsum
  have hpoint (i : α) (j : β) :
      Real.negMulLog (p i j) ≤
      -p i j*Real.log (rowMarginal p i)-p i j*Real.log (colMarginal p j)+
       (rowMarginal p i*colMarginal p j-p i j) := by
    have hh := cross_entropy_bound (p i j) (rowMarginal p i*colMarginal p j) (hp i j)
      (mul_nonneg (hr i) (hc j)) (fun h => mul_pos (h.trans_le (hp_row i j)) (h.trans_le (hp_col i j)))
    by_cases hz : p i j=0
    · simpa [hz] using hh
    · have hpos := lt_of_le_of_ne (hp i j) (Ne.symm hz)
      rw [Real.log_mul (hpos.trans_le (hp_row i j)).ne' (hpos.trans_le (hp_col i j)).ne'] at hh
      linarith
  have hcross : (∑ i,∑ j,-p i j*Real.log (rowMarginal p i))=shannon (rowMarginal p) := by
    unfold shannon Real.negMulLog rowMarginal
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul,← Finset.sum_neg_distrib]
  have hcross' : (∑ i,∑ j,-p i j*Real.log (colMarginal p j))=shannon (colMarginal p) := by
    unfold shannon Real.negMulLog colMarginal
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_mul,← Finset.sum_neg_distrib]
  have hprod : (∑ i,∑ j,rowMarginal p i*colMarginal p j)=1 := by
    simp_rw [← Finset.mul_sum,hsumc,mul_one]
    exact hsumr
  unfold shannon at ⊢
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i,∑ j,(-p i j*Real.log (rowMarginal p i)-p i j*Real.log (colMarginal p j)+
       (rowMarginal p i*colMarginal p j-p i j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      rw [hprod,hsum,hcross]
      simp only [neg_mul,Finset.sum_neg_distrib] at hcross'
      unfold shannon
      unfold shannon at hcross'
      linarith

end HeatCeiling
#print axioms HeatCeiling.cross_entropy_bound
#print axioms HeatCeiling.joint_entropy_subadditive

end

/-! Source module: EntropyIsometry -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Polynomial
namespace HeatCeiling
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem spectral_trace_power (A : Matrix α α ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (A^k).trace.re = ∑ i,hA.eigenvalues i ^ k := by
  have h := cfc_trace_eq_spectral A hA (fun x => x^k)
  rw [cfc_pow_id A k hA.isSelfAdjoint] at h
  simpa only [Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re] using congrArg Complex.re h

omit [DecidableEq α] [DecidableEq β] in
/-- A finite set of positive power moments determines every sum of a
function with F(0)=0, even when the two spectra have different lengths.
Exact finite Lagrange interpolation avoids any limiting argument. -/
theorem equal_positive_moments_sum (p : α → ℝ) (q : β → ℝ)
    (h : ∀ k : ℕ, k ≠ 0 → ∑ i,p i^k=∑ j,q j^k)
    (F : ℝ → ℝ) (hF : F 0=0) :
    ∑ i,F (p i)=∑ j,F (q j) := by
  let t := insert (0:ℝ) (Finset.univ.image p ∪ Finset.univ.image q)
  let P := Lagrange.interpolate t id F
  have he (x : ℝ) (hx : x∈t) : P.eval x=F x := by
    exact Lagrange.eval_interpolate_at_node F (fun _ _ _ _ hh => hh) hx
  have hzero : P.coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,he 0 (by simp [t]),hF]
  have hp (i : α) : F (p i)=P.eval (p i) := (he _ (by simp [t])).symm
  have hq (j : β) : F (q j)=P.eval (q j) := (he _ (by simp [t])).symm
  simp_rw [hp,hq,Polynomial.eval_eq_sum_range]
  calc
    _ = ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k*(∑ i,p i^k) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k*(∑ i,q i^k) := by
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k=0
      · subst k; simp [hzero]
      · rw [h k hk]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

/-- Rectangular efficient measurement isometries do not change the
spectral entropy, including zero eigenvalues and different dimensions. -/
theorem entropy_isometry (V : Matrix β α ℂ) (A : Matrix α α ℂ)
    (hV : Vᴴ*V=1) (hA : A.PosSemidef) :
    densityEntropy (V*A*Vᴴ)=densityEntropy A := by
  have hB : (V*A*Vᴴ).PosSemidef := hA.mul_mul_conjTranspose_same V
  rw [entropy_spectral_shannon _ hB.isHermitian,entropy_spectral_shannon _ hA.isHermitian]
  unfold shannon
  apply equal_positive_moments_sum _ _ _ _ Real.negMulLog_zero
  intro k hk
  rw [← spectral_trace_power (V*A*Vᴴ) hB.isHermitian k,
    ← spectral_trace_power A hA.isHermitian k]
  have hh := Matrix.trace_mul_pow_comm_of_ne_zero (V*A) Vᴴ hk
  rw [← Matrix.mul_assoc,hV,one_mul] at hh
  exact congrArg Complex.re hh

/-- Scaling the positive trace state by a classical outcome mass gives
the exact unnormalized entropy including zero probability. -/
theorem entropy_scale (A : Matrix α α ℂ) (hA : A.IsHermitian) (r : ℝ) :
    densityEntropy ((r:ℂ) • A) = r*densityEntropy A+Real.negMulLog r*A.trace.re := by
  have hB : (((r:ℂ) • A)).IsHermitian := by
    exact (show IsSelfAdjoint ((r:ℂ) • A) from IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) hA.isSelfAdjoint)
  have hpow : ∀ k : ℕ,k ≠ 0 → ∑ i,hB.eigenvalues i^k=∑ i,(r*hA.eigenvalues i)^k := by
    intro k hk
    rw [← spectral_trace_power _ hB k]
    simp_rw [mul_pow,← Finset.mul_sum]
    rw [← spectral_trace_power _ hA k,smul_pow,Matrix.trace_smul]
    simp only [smul_eq_mul,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hs := equal_positive_moments_sum hB.eigenvalues (fun i => r*hA.eigenvalues i) hpow Real.negMulLog Real.negMulLog_zero
  have hsum : ∑ i,hA.eigenvalues i=A.trace.re := by
    have hh := cfc_trace_eq_spectral A hA (id : ℝ → ℝ)
    rw [cfc_id ℝ A hA.isSelfAdjoint] at hh
    simpa [Complex.re_sum] using (congrArg Complex.re hh).symm
  rw [entropy_spectral_shannon _ hB,entropy_spectral_shannon _ hA]
  unfold shannon
  rw [hs]
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum]
  ring

theorem basisMap_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (basisMap U A).PosSemidef := by
  rw [basisMap_apply]
  exact hA.conjTranspose_mul_mul_same _

theorem basisMap_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    densityEntropy (basisMap U A)=densityEntropy A := by
  rw [basisMap_apply]
  change densityEntropy ((U:Matrix ι ι ℂ)ᴴ*A*(U:Matrix ι ι ℂ)) = _
  have hh := entropy_isometry ((U:Matrix ι ι ℂ)ᴴ) A
    (by rw [Matrix.conjTranspose_conjTranspose]; exact Unitary.coe_mul_star_self U) hA
  simpa only [Matrix.conjTranspose_conjTranspose] using hh

end HeatCeiling
#print axioms HeatCeiling.equal_positive_moments_sum
#print axioms HeatCeiling.entropy_isometry
#print axioms HeatCeiling.entropy_scale

end

/-! Source module: MeasurementEntropyCharge -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def measurementIsometry (M : κ → Matrix ι ι ℂ) : Matrix (ι × κ) ι ℂ :=
  fun ik j => M ik.2 ik.1 j

def measurementBlock (W : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) : Matrix ι ι ℂ :=
  W.submatrix (fun i => (i,k)) (fun i => (i,k))

def outcomeUnnormalized (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) :=
  M k*ρ*(M k)ᴴ

def outcomeProbability (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) : ℝ :=
  (outcomeUnnormalized M ρ k).trace.re

def outcomeNormalized (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) : Matrix ι ι ℂ :=
  (outcomeProbability M ρ k)⁻¹ • outcomeUnnormalized M ρ k

omit [DecidableEq κ] in
theorem stacked_isometry (M : κ → Matrix ι ι ℂ) (hM : (∑ k,(M k)ᴴ*M k)=1) :
    (measurementIsometry M)ᴴ*measurementIsometry M=1 := by
  ext i j
  have hh := congrArg (fun X : Matrix ι ι ℂ => X i j) hM
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] at hh ⊢
  unfold measurementIsometry
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact hh

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem measurement_block_identity (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) :
    measurementBlock ((measurementIsometry M)*ρ*(measurementIsometry M)ᴴ) k =
      outcomeUnnormalized M ρ k := by
  ext i j
  simp [measurementBlock,measurementIsometry,outcomeUnnormalized,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem block_unitary (U : κ → unitary (Matrix ι ι ℂ)) :
    Matrix.blockDiagonal (fun k => (U k:Matrix ι ι ℂ)) ∈ unitary (Matrix (ι × κ) (ι × κ) ℂ) := by
  constructor
  · change (Matrix.blockDiagonal fun k => (U k:Matrix ι ι ℂ))ᴴ * _ = _
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp only [show ∀ k, (U k:Matrix ι ι ℂ)ᴴ*(U k:Matrix ι ι ℂ)=1 from fun k => Unitary.coe_star_mul_self (U k)]
    exact Matrix.blockDiagonal_one
  · change (Matrix.blockDiagonal fun k => (U k:Matrix ι ι ℂ)) * (Matrix.blockDiagonal fun k => (U k:Matrix ι ι ℂ))ᴴ = _
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp only [show ∀ k, (U k:Matrix ι ι ℂ)*(U k:Matrix ι ι ℂ)ᴴ=1 from fun k => Unitary.coe_mul_star_self (U k)]
    exact Matrix.blockDiagonal_one

def blockUnitary (U : κ → unitary (Matrix ι ι ℂ)) : unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
  ⟨Matrix.blockDiagonal (fun k => (U k:Matrix ι ι ℂ)),block_unitary U⟩

theorem block_basis_identity (U : κ → unitary (Matrix ι ι ℂ))
    (W : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) :
    measurementBlock (basisMap (blockUnitary U) W) k =
      basisMap (U k) (measurementBlock W k) := by
  ext i j
  rw [basisMap_apply,basisMap_apply]
  change (((Matrix.blockDiagonal fun k => (U k:Matrix ι ι ℂ))ᴴ*W*
       Matrix.blockDiagonal (fun k => (U k:Matrix ι ι ℂ))) (i,k) (j,k)) = _
  rw [Matrix.blockDiagonal_conjTranspose]
  simp_rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    measurementBlock,Matrix.submatrix_apply]
  simp

/-- Entropy of the full matrix is bounded by summed entropies (unnormalised)
of its literal outcome blocks: block spectral bases and diagonal entropy. -/
theorem entropy_le_block_sum (W : Matrix (ι × κ) (ι × κ) ℂ) (hW : W.PosSemidef) :
    densityEntropy W ≤ ∑ k,densityEntropy (measurementBlock W k) := by
  have hPSD (k : κ) : (measurementBlock W k).PosSemidef := hW.submatrix _
  let U := fun k => (hPSD k).isHermitian.eigenvectorUnitary
  let B := blockUnitary U
  have hBPSD := basisMap_psd B W hW
  have he := entropy_le_diagonal _ hBPSD
  rw [basisMap_entropy B W hW] at he
  apply he.trans_eq
  unfold shannon
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [entropy_spectral_shannon _ (hPSD k).isHermitian]
  unfold shannon
  apply Finset.sum_congr rfl
  intro i _
  have hh := congrArg (fun X : Matrix ι ι ℂ => (X i i).re) (block_basis_identity U W k)
  change (basisMap B W (i,k) (i,k)).re=(basisMap (U k) (measurementBlock W k) i i).re at hh
  rw [eigenbasis_density _ (hPSD k).isHermitian] at hh
  simpa [diagonalDensity] using congrArg Real.negMulLog hh

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem outcome_psd (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (k : κ) :
    (outcomeUnnormalized M ρ k).PosSemidef := hρ.mul_mul_conjTranspose_same _

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem outcome_trace_nonneg (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (k : κ) :
    0 ≤ outcomeProbability M ρ k := by
  unfold outcomeProbability
  rw [Matrix.trace,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp ((outcome_psd M ρ hρ k).diag_nonneg (i:=i))).1

omit [Fintype κ] [DecidableEq κ] in
theorem outcome_trace_real (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (k : κ) :
    (outcomeUnnormalized M ρ k).trace = (outcomeProbability M ρ k:ℂ) := by
  have h := (outcome_psd M ρ hρ k).isHermitian
  have hh := cfc_trace_eq_spectral _ h id
  rw [cfc_id ℝ _ h.isSelfAdjoint] at hh
  unfold outcomeProbability
  rw [hh]
  simp [Complex.re_sum,Complex.ofReal_sum]

omit [Fintype κ] [DecidableEq κ] in
theorem entropy_outcome_split (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (k : κ) :
    densityEntropy (outcomeUnnormalized M ρ k) =
      Real.negMulLog (outcomeProbability M ρ k)+outcomeProbability M ρ k*densityEntropy (outcomeNormalized M ρ k) := by
  let p := outcomeProbability M ρ k
  by_cases hp : p=0
  · have hzero : outcomeUnnormalized M ρ k=0 := (outcome_psd M ρ hρ k).trace_eq_zero_iff.mp (by rw [outcome_trace_real M ρ hρ,show outcomeProbability M ρ k=0 from hp,Complex.ofReal_zero])
    rw [hzero]
    change densityEntropy (0:Matrix ι ι ℂ)=Real.negMulLog p+p*_
    simp [hp,densityEntropy]
  · have hnorm : (outcomeNormalized M ρ k).PosSemidef := (outcome_psd M ρ hρ k).smul (inv_nonneg.mpr (outcome_trace_nonneg M ρ hρ k))
    have htr : (outcomeNormalized M ρ k).trace=1 := by
      unfold outcomeNormalized
      rw [Matrix.trace_smul,outcome_trace_real M ρ hρ]
      change ((p⁻¹:ℝ):ℂ)*(p:ℂ)=1
      rw [← Complex.ofReal_mul,inv_mul_cancel₀ hp,Complex.ofReal_one]
    have he : outcomeUnnormalized M ρ k = ((p:ℝ):ℂ) • outcomeNormalized M ρ k := by
      unfold outcomeNormalized
      change outcomeUnnormalized M ρ k = (p:ℂ) • ((p⁻¹:ℝ):ℂ) • outcomeUnnormalized M ρ k
      rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp,Complex.ofReal_one,one_smul]
    rw [he,entropy_scale _ hnorm.isHermitian p,htr]
    simp [p,add_comm]

/-- Actual efficient measurement entropy charge. Singular inputs and zero
probability outcomes included. Every outcome uses one arbitrary Kraus
matrix; see convention outcomeNormalized=0 when p=0. -/
theorem efficient_measurement_entropy_charge (M : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (hM : (∑ k,(M k)ᴴ*M k)=1) :
    densityEntropy ρ ≤ shannon (outcomeProbability M ρ)+
      ∑ k,outcomeProbability M ρ k*densityEntropy (outcomeNormalized M ρ k) := by
  let V := measurementIsometry M
  have hW : (V*ρ*Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hh := entropy_le_block_sum _ hW
  rw [entropy_isometry V ρ (stacked_isometry M hM) hρ] at hh
  apply hh.trans_eq
  simp_rw [show ∀ k,measurementBlock (V*ρ*Vᴴ) k=outcomeUnnormalized M ρ k from measurement_block_identity M ρ,
    entropy_outcome_split M ρ hρ,Finset.sum_add_distrib]
  rfl

omit [DecidableEq κ] in
theorem outcome_probabilities_sum (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hM : (∑ k,(M k)ᴴ*M k)=1) : ∑ k,outcomeProbability M ρ k=ρ.trace.re := by
  unfold outcomeProbability outcomeUnnormalized
  rw [← Complex.re_sum,← Matrix.trace_sum]
  have hh : (∑ k,M k*ρ*(M k)ᴴ).trace =
      ((∑ k,(M k)ᴴ*M k)*ρ).trace := by
    rw [Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.trace_mul_cycle]
  rw [hh,hM,one_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem normalized_positive_outcome (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (k : κ) (hp : 0 < outcomeProbability M ρ k) :
    (outcomeNormalized M ρ k).PosSemidef ∧ (outcomeNormalized M ρ k).trace=1 := by
  refine ⟨(outcome_psd M ρ hρ k).smul (inv_nonneg.mpr hp.le),?_⟩
  unfold outcomeNormalized
  rw [Matrix.trace_smul,outcome_trace_real M ρ hρ]
  change (((outcomeProbability M ρ k)⁻¹:ℝ):ℂ)*((outcomeProbability M ρ k):ℂ)=1
  rw [← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one]

end HeatCeiling
#print axioms HeatCeiling.efficient_measurement_entropy_charge

#print axioms HeatCeiling.outcome_probabilities_sum
#print axioms HeatCeiling.normalized_positive_outcome

end

/-! Source module: QuantumEntropySubadditivity -/
noncomputable section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace HeatCeiling

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def marginalA (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  ∑ j : β,ρ.submatrix (fun i => (i,j)) (fun i => (i,j))
def marginalB (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  ∑ i : α,ρ.submatrix (fun j => (i,j)) (fun j => (i,j))

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem marginalA_apply (ρ : Matrix (α × β) (α × β) ℂ) (i k : α) :
    marginalA ρ i k = ∑ j,ρ (i,j) (k,j) := by simp [marginalA,Matrix.sum_apply,Matrix.submatrix_apply]
omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem marginalB_apply (ρ : Matrix (α × β) (α × β) ℂ) (j l : β) :
    marginalB ρ j l = ∑ i,ρ (i,j) (i,l) := by simp [marginalB,Matrix.sum_apply,Matrix.submatrix_apply]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem marginalA_psd (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) :
    (marginalA ρ).PosSemidef := Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _
omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem marginalB_psd (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) :
    (marginalB ρ).PosSemidef := Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _

omit [DecidableEq α] [DecidableEq β] in
theorem marginalA_trace (ρ : Matrix (α × β) (α × β) ℂ) : (marginalA ρ).trace = ρ.trace := by
  simp [Matrix.trace,marginalA_apply,Fintype.sum_prod_type]
omit [DecidableEq α] [DecidableEq β] in
theorem marginalB_trace (ρ : Matrix (α × β) (α × β) ℂ) : (marginalB ρ).trace = ρ.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag]
  simp_rw [marginalB_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

def productUnitary (U : unitary (Matrix α α ℂ)) (V : unitary (Matrix β β ℂ)) :
    unitary (Matrix (α × β) (α × β) ℂ) :=
  ⟨(U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ), by
    constructor
    · change ((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))ᴴ * _ = _
      rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
      rw [show (U:Matrix α α ℂ)ᴴ*(U:Matrix α α ℂ)=1 from Unitary.coe_star_mul_self U,
        show (V:Matrix β β ℂ)ᴴ*(V:Matrix β β ℂ)=1 from Unitary.coe_star_mul_self V,Matrix.one_kronecker_one]
    · change ((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))*((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))ᴴ = _
      rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
      rw [show (U:Matrix α α ℂ)*(U:Matrix α α ℂ)ᴴ=1 from Unitary.coe_mul_star_self U,
        show (V:Matrix β β ℂ)*(V:Matrix β β ℂ)ᴴ=1 from Unitary.coe_mul_star_self V,Matrix.one_kronecker_one]⟩

/-- Exact product-basis covariance of the first reduced state. -/
theorem marginalA_product_basis (U : unitary (Matrix α α ℂ)) (V : unitary (Matrix β β ℂ))
    (ρ : Matrix (α × β) (α × β) ℂ) :
    marginalA (basisMap (productUnitary U V) ρ)=basisMap U (marginalA ρ) := by
  classical
  ext i k
  rw [marginalA_apply,basisMap_apply,basisMap_apply]
  change (∑ j, (((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))ᴴ*ρ*
      ((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))) (i,j) (k,j)) = _
  simp_rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_kronecker,Matrix.kronecker_apply,
    marginalA_apply]
  -- Expand nested sums and move the summed B output index inward to its
  -- orthogonality contraction V V†.
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  let a (x x' : α) (y y' j : β) := (U:Matrix α α ℂ)ᴴ i x *
      (V:Matrix β β ℂ)ᴴ j y * ρ (x,y) (x',y') *
      ((U:Matrix α α ℂ) x' k * (V:Matrix β β ℂ) y' j)
  change (∑ j,∑ x',∑ y',∑ x,∑ y,a x x' y y' j) = _
  have hswap : (∑ j,∑ x',∑ y',∑ x,∑ y,a x x' y y' j) =
      ∑ x',∑ x,∑ y',∑ y,∑ j,a x x' y y' j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x' _
    rw [Finset.sum_comm]
    -- now y',j,x,y -> x,y',y,j
    calc
      _ = ∑ y',∑ x,∑ j,∑ y,a x x' y y' j := by
        apply Finset.sum_congr rfl; intro y' _; rw [Finset.sum_comm]
      _ = ∑ x,∑ y',∑ j,∑ y,a x x' y y' j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y' _
        rw [Finset.sum_comm]
  rw [hswap]
  have horth (y y' : β) : ∑ j,(V:Matrix β β ℂ) y' j*(V:Matrix β β ℂ)ᴴ j y =
      (1:Matrix β β ℂ) y' y := by
    rw [← Matrix.mul_apply]
    exact congrArg (fun X : Matrix β β ℂ => X y' y) (Unitary.coe_mul_star_self V)
  have hterm (x x' : α) (y y' : β) :
      (∑ j,a x x' y y' j) = ((U:Matrix α α ℂ)ᴴ i x *ρ (x,y) (x',y')*(U:Matrix α α ℂ) x' k)*
        (1:Matrix β β ℂ) y' y := by
    rw [← horth,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    unfold a
    ring
  simp_rw [hterm]
  simp [Matrix.one_apply,Finset.sum_mul]

theorem marginalB_product_basis (U : unitary (Matrix α α ℂ)) (V : unitary (Matrix β β ℂ))
    (ρ : Matrix (α × β) (α × β) ℂ) :
    marginalB (basisMap (productUnitary U V) ρ)=basisMap V (marginalB ρ) := by
  classical
  ext j l
  rw [marginalB_apply,basisMap_apply,basisMap_apply]
  change (∑ i, (((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))ᴴ*ρ*
      ((U:Matrix α α ℂ) ⊗ₖ (V:Matrix β β ℂ))) (i,j) (i,l)) = _
  simp_rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_kronecker,Matrix.kronecker_apply,
    marginalB_apply,Finset.sum_mul,Finset.mul_sum]
  let a (x x' i : α) (y y' : β) := (U:Matrix α α ℂ)ᴴ i x *
      (V:Matrix β β ℂ)ᴴ j y * ρ (x,y) (x',y') *
      ((U:Matrix α α ℂ) x' i * (V:Matrix β β ℂ) y' l)
  change (∑ i,∑ x',∑ y',∑ x,∑ y,a x x' i y y') = _
  have hswap : (∑ i,∑ x',∑ y',∑ x,∑ y,a x x' i y y') =
      ∑ y',∑ y,∑ x',∑ x,∑ i,a x x' i y y' := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x',∑ y',∑ i,∑ x,∑ y,a x x' i y y' := by
        apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_comm]
      _ = ∑ y',∑ x',∑ i,∑ x,∑ y,a x x' i y y' := Finset.sum_comm
      _ = ∑ y',∑ x',∑ y,∑ x,∑ i,a x x' i y y' := by
        apply Finset.sum_congr rfl; intro y' _
        apply Finset.sum_congr rfl; intro x' _
        rw [Finset.sum_comm]
        calc
          _ = ∑ x,∑ y,∑ i,a x x' i y y' := by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
          _ = _ := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro y' _
        rw [Finset.sum_comm]
  rw [hswap]
  have horth (x x' : α) : ∑ i,(U:Matrix α α ℂ) x' i*(U:Matrix α α ℂ)ᴴ i x =
      (1:Matrix α α ℂ) x' x := by
    rw [← Matrix.mul_apply]
    exact congrArg (fun X : Matrix α α ℂ => X x' x) (Unitary.coe_mul_star_self U)
  have hterm (x x' : α) (y y' : β) :
      (∑ i,a x x' i y y') = ((V:Matrix β β ℂ)ᴴ j y *ρ (x,y) (x',y')*(V:Matrix β β ℂ) y' l)*
        (1:Matrix α α ℂ) x' x := by
    rw [← horth,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold a
    ring
  simp_rw [hterm]
  simp [Matrix.one_apply,Finset.sum_mul]

/-- Actual quantum subadditivity for finite PSD trace-one matrices,
including rank-deficient marginal and joint states. -/
theorem quantum_entropy_subadditive (ρ : Matrix (α × β) (α × β) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    densityEntropy ρ ≤ densityEntropy (marginalA ρ)+densityEntropy (marginalB ρ) := by
  let U := (marginalA_psd ρ hρ).isHermitian.eigenvectorUnitary
  let V := (marginalB_psd ρ hρ).isHermitian.eigenvectorUnitary
  let W := basisMap (productUnitary U V) ρ
  have hW := basisMap_psd (productUnitary U V) ρ hρ
  let p (i : α) (j : β) := (W (i,j) (i,j)).re
  have hp : ∀ i j,0 ≤ p i j := fun i j =>
    (Complex.nonneg_iff.mp (hW.diag_nonneg (i:=(i,j)))).1
  have hsum : ∑ i,∑ j,p i j=1 := by
    have hh : W.trace=1 := by rw [basisMap_trace,htr]
    simpa [Matrix.trace,Fintype.sum_prod_type,Complex.re_sum,p] using congrArg Complex.re hh
  have hr (i : α) : rowMarginal p i=(marginalA_psd ρ hρ).isHermitian.eigenvalues i := by
    have hh := congrArg (fun X : Matrix α α ℂ => (X i i).re) (marginalA_product_basis U V ρ)
    change (marginalA W i i).re=(basisMap U (marginalA ρ) i i).re at hh
    rw [eigenbasis_density _ (marginalA_psd ρ hρ).isHermitian,marginalA_apply,Complex.re_sum] at hh
    simpa [rowMarginal,p,diagonalDensity] using hh
  have hc (j : β) : colMarginal p j=(marginalB_psd ρ hρ).isHermitian.eigenvalues j := by
    have hh := congrArg (fun X : Matrix β β ℂ => (X j j).re) (marginalB_product_basis U V ρ)
    change (marginalB W j j).re=(basisMap V (marginalB ρ) j j).re at hh
    rw [eigenbasis_density _ (marginalB_psd ρ hρ).isHermitian,marginalB_apply,Complex.re_sum] at hh
    simpa [colMarginal,p,diagonalDensity] using hh
  rw [← basisMap_entropy (productUnitary U V) ρ hρ]
  refine (entropy_le_diagonal W hW).trans ?_
  have hh := joint_entropy_subadditive p hp hsum
  rw [show rowMarginal p=(marginalA_psd ρ hρ).isHermitian.eigenvalues from funext hr,
      show colMarginal p=(marginalB_psd ρ hρ).isHermitian.eigenvalues from funext hc] at hh
  rw [entropy_spectral_shannon _ (marginalA_psd ρ hρ).isHermitian,
    entropy_spectral_shannon _ (marginalB_psd ρ hρ).isHermitian]
  exact hh

def resetIsometry (a : α) : Matrix (α × β) β ℂ :=
  fun ij k => if ij.1=a ∧ ij.2=k then 1 else 0

def resetStateA (ρ : Matrix (α × β) (α × β) ℂ) (a : α) :
    Matrix (α × β) (α × β) ℂ :=
  fun ij kl => if ij.1=a ∧ kl.1=a then marginalB ρ ij.2 kl.2 else 0

theorem reset_isometry (a : α) : (resetIsometry (β:=β) a)ᴴ*resetIsometry (β:=β) a=(1:Matrix β β ℂ) := by
  classical
  ext j k
  by_cases h : j=k
  · subst k
    simp [resetIsometry,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]
    have he (x : α) (y : β) :
        (if x=a ∧ y=j then if x=a ∧ y=j then (1:ℂ) else 0 else 0) =
          if x=a then if y=j then 1 else 0 else 0 := by
      by_cases hx:x=a <;> by_cases hy:y=j <;> simp [hx,hy]
    simp_rw [he]
    simp
  · simp [resetIsometry,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,h]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    by_cases hx:x=a <;> by_cases hy:y=j <;> by_cases hz:y=k <;> simp_all


theorem reset_state_identity (ρ : Matrix (α × β) (α × β) ℂ) (a : α) :
    resetStateA ρ a=(resetIsometry (α:=α) (β:=β) a : Matrix (α × β) β ℂ)*(marginalB ρ)*(resetIsometry (α:=α) (β:=β) a)ᴴ := by
  classical
  ext ij kl
  rcases ij with ⟨i,j⟩
  rcases kl with ⟨k,l⟩
  by_cases hi : i=a <;> by_cases hk : k=a <;>
    simp [resetStateA,resetIsometry,Matrix.mul_apply,Matrix.conjTranspose_apply,hi,hk]

/-- Exact entropy charge of resetting a physical subsystem to a pure basis
state. Includes arbitrary entangled, mixed and singular joint states. -/
theorem quantum_reset_entropy_charge (ρ : Matrix (α × β) (α × β) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (a : α) :
    densityEntropy ρ-densityEntropy (resetStateA ρ a) ≤ Real.log (Fintype.card α:ℝ) := by
  rw [reset_state_identity,entropy_isometry _ _ (reset_isometry a) (marginalB_psd ρ hρ)]
  have hs := quantum_entropy_subadditive ρ hρ htr
  have hc := density_entropy_le_log_card _ (marginalA_psd ρ hρ) ((marginalA_trace ρ).trans htr)
  linarith

end HeatCeiling
#print axioms HeatCeiling.quantum_entropy_subadditive

#print axioms HeatCeiling.quantum_reset_entropy_charge

end

/-! Source module: QuantumChargeLedger -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling
variable {α β κ γ : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq κ]

abbrev ChargeState := Matrix (α × β) (α × β) ℂ

def physicalOperationPost (ρ : ChargeState (α:=α) (β:=β))
    (M : κ → ChargeState (α:=α) (β:=β)) (a : α) (measure : Bool) : ℝ :=
  if measure then ∑ k,outcomeProbability M ρ k*densityEntropy (outcomeNormalized M ρ k)
  else densityEntropy (resetStateA ρ a)

def physicalOperationCost (ρ : ChargeState (α:=α) (β:=β))
    (M : κ → ChargeState (α:=α) (β:=β)) (measure : Bool) : ℝ :=
  if measure then shannon (outcomeProbability M ρ) else Real.log (Fintype.card α:ℝ)

theorem physical_operation_charge (ρ : ChargeState (α:=α) (β:=β)) (hρ : ρ.PosSemidef)
    (htr : ρ.trace=1) (M : κ → ChargeState (α:=α) (β:=β)) (a : α) (measure : Bool)
    (hM : (∑ k,(M k)ᴴ*M k)=1) :
    densityEntropy ρ-physicalOperationPost ρ M a measure ≤ physicalOperationCost ρ M measure := by
  cases measure
  · simpa [physicalOperationPost,physicalOperationCost] using quantum_reset_entropy_charge ρ hρ htr a
  · have hh := efficient_measurement_entropy_charge M ρ hρ hM
    simp [physicalOperationPost,physicalOperationCost]
    linarith

/-- Weighted charge for every boundary operation of a synchronized finite
tree. The expected post-operation entropy in the record kernel is bound
to the literal Kraus or reset formula, not to an assumed charge bound. -/
theorem adaptive_physical_operation_charges
    (p : ℕ → γ → ℝ) (T : ℕ → γ → γ → ℝ) (S₀ : ℕ → γ → ℝ) (N : ℕ)
    (ρ : ℕ → γ → ChargeState (α:=α) (β:=β))
    (M : ℕ → γ → κ → ChargeState (α:=α) (β:=β))
    (a : ℕ → γ → α) (measure : ℕ → γ → Bool)
    (hp : ∀ n<N,∀ x,0 ≤ p n x)
    (hρ : ∀ n<N,∀ x,(ρ n x).PosSemidef) (htr : ∀ n<N,∀ x,(ρ n x).trace=1)
    (hM : ∀ n<N,∀ x,(∑ k,(M n x k)ᴴ*M n x k)=1)
    (hbind : ∀ n<N,∀ x, (∑ y,T n x y*S₀ (n+1) y) =
      physicalOperationPost (ρ n x) (M n x) (a n x) (measure n x)) :
    (∑ n ∈ Finset.range N, levelRemoved p T S₀ (fun n x => densityEntropy (ρ n x)) n) ≤
      ∑ n ∈ Finset.range N,∑ x,p n x * physicalOperationCost (ρ n x) (M n x) (measure n x) := by
  apply Finset.sum_le_sum; intro n hn
  have hn' := Finset.mem_range.mp hn
  unfold levelRemoved
  apply Finset.sum_le_sum; intro x _
  rw [hbind n hn' x]
  exact mul_le_mul_of_nonneg_left
    (physical_operation_charge (ρ n x) (hρ n hn' x) (htr n hn' x) (M n x) (a n x) (measure n x) (hM n hn' x))
    (hp n hn' x)

end HeatCeiling
#print axioms HeatCeiling.physical_operation_charge
#print axioms HeatCeiling.adaptive_physical_operation_charges

end
