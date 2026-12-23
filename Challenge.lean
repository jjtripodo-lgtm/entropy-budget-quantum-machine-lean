module
public import Mathlib

@[expose] public section
noncomputable section

section
open scoped BigOperators
open Set
namespace HeatCeiling

def f (s : ℝ) : ℝ := 1 / (1 + Real.exp s)

def L (u : ℝ) : ℝ := Real.log (u / (1-u))

def i (s u : ℝ) : ℝ := (u-f s) * L u

def q (s u : ℝ) : ℝ := s * (u-f s)

def h (s u lam : ℝ) : ℝ := q s u - lam * i s u

def D (f0 u : ℝ) : ℝ := Real.log u - Real.log (1-u) + (u-f0)/(u*(1-u))

def D2 (f0 u : ℝ) : ℝ := (u*(1-2*f0)+f0)/(u^2*(1-u)^2)

def pop (a b : ℝ) : ℝ := b/(a+b)

def weight (s a b w : ℝ) : ℝ := (1+Real.exp (-s))*w*(a+b)

def current (s a b w : ℝ) : ℝ := w*(b-Real.exp (-s)*a)
end HeatCeiling
end

section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set
namespace HeatCeiling
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
def bathBudgetMatrix (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    ∑ k, ((1+Real.exp (-s k) : ℝ) : ℂ) • ((K k)ᴴ * K k + K k * (K k)ᴴ)

def bathDiagonal (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (j : ι) : ℝ :=
    ∑ k, (1+Real.exp (-s k)) *
      ((∑ x, Complex.normSq (K k x j)) + ∑ x, Complex.normSq (K k j x))

def spectralHeat (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ) : ℝ :=
  ∑ j : κ × ι × ι, s j.1 * current (s j.1) (p j.2.1) (p j.2.2)
    (Complex.normSq (K j.1 j.2.1 j.2.2))

def spectralEntropy (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (p : ι → ℝ) : ℝ :=
  ∑ j : κ × ι × ι, current (s j.1) (p j.2.1) (p j.2.2)
    (Complex.normSq (K j.1 j.2.1 j.2.2)) * Real.log (p j.2.2/p j.2.1)
end HeatCeiling
end

section
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set
namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def diagonalDensity (p : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun j => (p j : ℂ))

def dissipator (K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    K * ρ * Kᴴ - (1/2:ℂ) • (Kᴴ*K*ρ + ρ*(Kᴴ*K))

def pairedDissipator (s : ℝ) (K ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  dissipator K ρ + (Real.exp (-s):ℝ) • dissipator Kᴴ ρ
end HeatCeiling
end

section

namespace HeatCeiling

def mix (u w : ℝ) : ℝ := (u-w)/(2*u-1)

def m0e (u w : ℝ) : ℝ := (1-mix u w)*u/w

def m1e (u w : ℝ) : ℝ := mix u w*(1-u)/w

def m0g (u w : ℝ) : ℝ := (1-mix u w)*(1-u)/(1-w)

def m1g (u w : ℝ) : ℝ := mix u w*u/(1-w)

def binaryS (u : ℝ) : ℝ := -u*Real.log u-(1-u)*Real.log (1-u)

def waitPop (s Γ u t : ℝ) : ℝ := f s+(u-f s)*Real.exp (-Γ*t)

def cycleEntropyDrop (s Γ u t : ℝ) : ℝ := binaryS (waitPop s Γ u t)-binaryS u

def cycleHeat (s Γ u t : ℝ) : ℝ := s*(u-f s)*(1-Real.exp (-Γ*t))
end HeatCeiling
end

section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Polynomial
namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
def traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
def basisMap (U : unitary (Matrix ι ι ℂ)) :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ (star U)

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

def eigJump (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (K : κ → Matrix ι ι ℂ) :
  κ → Matrix ι ι ℂ := fun k => basisMap hA.eigenvectorUnitary (K k)

def densityEntropy (A : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x => -x*Real.log x) A).trace.re
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
def neutralVelocity (L : ν → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k, dissipator (L k) ρ

def unitalBalance (L : ν → Matrix ι ι ℂ) : Prop :=
  (∑ k, L k * (L k)ᴴ) = ∑ k, (L k)ᴴ * L k
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
def thermalEntropyRate (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) : ℝ :=
  -((cfc Real.log A)*bathVelocity s K A).trace.re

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
  sorry
end HeatCeiling
end

section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
def entropyRate (A V : ℝ → Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  -((cfc Real.log (A t))*V t).trace.re
end HeatCeiling
end

section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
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
  sorry
end HeatCeiling
end

section
open Set Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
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
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling

def qubitPop (u : ℝ) : Fin 2 → ℝ := ![1-u,u]

def qubitDensity (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonalDensity (qubitPop u)

def qubitJump : Matrix (Fin 2) (Fin 2) ℂ := fun x y => if x=0 ∧ y=1 then 1 else 0

def qubitBath (_k : Unit) : Matrix (Fin 2) (Fin 2) ℂ := qubitJump

theorem qubit_actual_frontier (s u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    (qubitDensity u).PosDef ∧ (qubitDensity u).trace = 1 ∧
    heatRate (fun _ : Unit => s) qubitBath (qubitDensity u) = Γ*q s u ∧
    HasDerivAt (fun t => qubitDensity (waitPop s Γ u t))
      (pairedDissipator s qubitJump (qubitDensity u)) 0 ∧
    HasDerivAt (fun t => densityEntropy (qubitDensity (waitPop s Γ u t))) (Γ*i s u) 0 := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

def feedbackKraus0 (u w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalDensity ![Real.sqrt (m0g u w), Real.sqrt (m0e u w)]

def feedbackKraus1 (u w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalDensity ![Real.sqrt (m1g u w), Real.sqrt (m1e u w)]

def qubitFlip : Matrix (Fin 2) (Fin 2) ℂ := fun x y => if x ≠ y then 1 else 0
end HeatCeiling
end

section
open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace HeatCeiling

theorem actual_feedback_cycle (s u : ℝ) (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let w := waitPop s (1+Real.exp (-s)) u t
      (feedbackKraus0 u w)ᴴ*feedbackKraus0 u w + (feedbackKraus1 u w)ᴴ*feedbackKraus1 u w = 1 ∧
      feedbackKraus0 u w*qubitDensity w*(feedbackKraus0 u w)ᴴ =
        ((1-mix u w:ℝ):ℂ) • qubitDensity u ∧
      qubitFlip*(feedbackKraus1 u w*qubitDensity w*(feedbackKraus1 u w)ᴴ)*qubitFlipᴴ =
        ((mix u w:ℝ):ℂ) • qubitDensity u ∧
      0 ≤ mix u w ∧ mix u w ≤ 1 := by
  sorry

theorem actual_feedback_heat_entropy_rates (s u : ℝ) (_hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    Tendsto (fun t => (∫ r in 0..t, heatRate (fun _ : Unit => s) qubitBath
        (qubitDensity (waitPop s Γ u r)))/t) (𝓝[>] 0) (𝓝 (Γ*q s u)) ∧
    Tendsto (fun t => (densityEntropy (qubitDensity (waitPop s Γ u t))-
      densityEntropy (qubitDensity u))/t) (𝓝[>] 0) (𝓝 (Γ*i s u)) := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators
namespace HeatCeiling
variable {α : Type*} [Fintype α]
theorem finite_feedback_frontier (p duration Q ΔS : α → ℝ)
    {Γ τ Y m I S₀ S₁ : ℝ} (hY : 0 < Y) (hΓ : 0 < Γ) (hτ : 0 < τ)
    (hm : m ∈ Ioo (f Y) (1/2)) (hd : D (f Y) m = 0)
    (hp : ∀ k, 0 ≤ p k) (hclock : ∑ k,p k*duration k = τ)
    (hledger : ∑ k,p k*ΔS k = I+S₁-S₀)
    (hfloor : ∀ k, Γ*duration k*i Y m ≤ ΔS k)
    (hsupport : ∀ k w, w ∈ Ioo (0:ℝ) 1 → 0 < D (f Y) w →
      Q k-(Y/D (f Y) w)*ΔS k ≤ Γ*duration k*h Y w (Y/D (f Y) w)) :
    ∃ v ∈ Ico m 1, i Y v = (I+S₁-S₀)/(Γ*τ) ∧ ∑ k,p k*Q k ≤ Γ*τ*q Y v := by
  sorry
end HeatCeiling
end
section
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def recordedWait (s t : ℝ) (ρ : QubitMatrix) : QubitMatrix :=
  (Real.exp (-(1+Real.exp (-s))*t):ℂ) • ρ +
    (((1-Real.exp (-(1+Real.exp (-s))*t)):ℝ):ℂ) • ρ.trace • qubitDensity (f s)

def recordedOutcome (s u t : ℝ) (b : Bool) (ρ : QubitMatrix) : QubitMatrix :=
  let w := waitPop s (1+Real.exp (-s)) u t
  let R := recordedWait s t ρ
  if b then qubitFlip*(feedbackKraus1 u w*R*(feedbackKraus1 u w)ᴴ)*qubitFlipᴴ
  else feedbackKraus0 u w*R*(feedbackKraus0 u w)ᴴ

def outcomeWeight (u w : ℝ) (b : Bool) : ℝ := if b then mix u w else 1-mix u w

def recordedRun (s u t : ℝ) : List Bool → QubitMatrix → QubitMatrix
  | [],ρ => ρ
  | b::bs,ρ => recordedRun s u t bs (recordedOutcome s u t b ρ)

def recordWeight (u w : ℝ) : List Bool → ℝ
  | [] => 1
  | b::bs => outcomeWeight u w b*recordWeight u w bs

def recordMass (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,ρ => ρ.trace.re
  | n+1,ρ => recordMass s u t n (recordedOutcome s u t false ρ) +
             recordMass s u t n (recordedOutcome s u t true ρ)

def recordHeat (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,_ => 0
  | n+1,ρ => (∫ z in 0..t,heatRate (fun _ : Unit => s) qubitBath (recordedWait s z ρ)) +
      recordHeat s u t n (recordedOutcome s u t false ρ) +
      recordHeat s u t n (recordedOutcome s u t true ρ)

def recordEntropyMass (ρ : QubitMatrix) : ℝ :=
  ρ.trace.re*densityEntropy (((ρ.trace.re)⁻¹:ℝ) • ρ)

def recordedRemoval (s u t : ℝ) (ρ : QubitMatrix) : ℝ :=
  recordEntropyMass (recordedWait s t ρ) -
  recordEntropyMass (recordedOutcome s u t false ρ) -
  recordEntropyMass (recordedOutcome s u t true ρ)

def recordTotalRemoval (s u t : ℝ) : ℕ → QubitMatrix → ℝ
  | 0,_ => 0
  | n+1,ρ => recordedRemoval s u t ρ +
      recordTotalRemoval s u t n (recordedOutcome s u t false ρ) +
      recordTotalRemoval s u t n (recordedOutcome s u t true ρ)

theorem repeated_cycle_limit (s u : ℝ) (n : ℝ → ℕ)
    (hs : 0 ≤ s) (hu : 1/2 < u) (hu1 : u < 1)
    (hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < n t) :
    let Γ := ‖bathBudgetMatrix (fun _ : Unit => s) qubitBath‖
    Tendsto (fun t => recordHeat s u t (n t) (qubitDensity u)/((n t:ℝ)*t)) (𝓝[>] 0) (𝓝 (Γ*q s u)) ∧
    Tendsto (fun t => recordTotalRemoval s u t (n t) (qubitDensity u)/((n t:ℝ)*t)) (𝓝[>] 0) (𝓝 (Γ*i s u)) := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators
namespace HeatCeiling
variable {α : Type*} [Fintype α]

def levelEntropy (p : ℕ → α → ℝ) (S : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*S n x

def levelContinuous (p : ℕ → α → ℝ) (S₀ S₁ : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*(S₁ n x-S₀ n x)

def levelRemoved (p : ℕ → α → ℝ) (T : ℕ → α → α → ℝ)
    (S₀ S₁ : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∑ x,p n x*(S₁ n x-∑ y,T n x y*S₀ (n+1) y)
end HeatCeiling
end

section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]

local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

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
  sorry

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
  sorry
end HeatCeiling
end

section
open Set Filter
open scoped Topology BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling
def purificationKappa (Y : ℝ) : ℝ :=
  sSup ((fun u => -i Y u) '' Ioo (0:ℝ) 1)

theorem lambert_root_exists : ∃! v : ℝ, 0 < v ∧ v < 1 ∧ Real.log v = -1-v := by
  sorry

theorem kappa_limit {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (hve : Real.log v = -1-v) :
    Tendsto purificationKappa atTop (𝓝 v) := by
  sorry

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem physical_purification_ceiling (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : κ → ℝ) (K : κ → Matrix ι ι ℂ) {Y : ℝ} (hY : 0 < Y)
    (htr : A.trace=1) (hp : ∀ j, 0 < hA.eigenvalues j)
    (hs : ∀ k, 0 ≤ s k) (hsY : ∀ k,s k ≤ Y) :
    -purificationKappa Y*‖bathBudgetMatrix s K‖ ≤ thermalEntropyRate s K A := by
  sorry

theorem physical_purification_attained {Y : ℝ} (hY : 0 < Y) :
    ∃ u ∈ Ioo (0:ℝ) 1, let Γ := ‖bathBudgetMatrix (fun _ : Unit => Y) qubitBath‖
      (qubitDensity u).PosDef ∧ (qubitDensity u).trace=1 ∧
      HasDerivAt (fun t => qubitDensity (waitPop Y Γ u t))
        (pairedDissipator Y qubitJump (qubitDensity u)) 0 ∧
      HasDerivAt (fun t => densityEntropy (qubitDensity (waitPop Y Γ u t)))
        (-purificationKappa Y*Γ) 0 := by
  sorry
end HeatCeiling
end

section
open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace HeatCeiling
variable {ι κ ν α : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] [DecidableEq ι]

local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _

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
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shannon {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ i,Real.negMulLog (p i)

theorem entropy_le_diagonal (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    densityEntropy A ≤ shannon (fun i => (A i i).re) := by
  sorry

theorem density_entropy_nonnegative (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htr : A.trace=1) :
    0 ≤ densityEntropy A := by
  sorry

theorem shannon_le_log_card {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ i,0 ≤ p i) (hpsum : ∑ i,p i=1) :
    shannon p ≤ Real.log (Fintype.card α : ℝ) := by
  sorry

theorem density_entropy_le_log_card (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htr : A.trace=1) :
    densityEntropy A ≤ Real.log (Fintype.card ι : ℝ) := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Polynomial
namespace HeatCeiling
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem entropy_isometry (V : Matrix β α ℂ) (A : Matrix α α ℂ)
    (hV : Vᴴ*V=1) (hA : A.PosSemidef) :
    densityEntropy (V*A*Vᴴ)=densityEntropy A := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace HeatCeiling
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def outcomeUnnormalized (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) :=
  M k*ρ*(M k)ᴴ

def outcomeProbability (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) : ℝ :=
  (outcomeUnnormalized M ρ k).trace.re

def outcomeNormalized (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (k : κ) : Matrix ι ι ℂ :=
  (outcomeProbability M ρ k)⁻¹ • outcomeUnnormalized M ρ k

theorem efficient_measurement_entropy_charge (M : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (hM : (∑ k,(M k)ᴴ*M k)=1) :
    densityEntropy ρ ≤ shannon (outcomeProbability M ρ)+
      ∑ k,outcomeProbability M ρ k*densityEntropy (outcomeNormalized M ρ k) := by
  sorry

omit [DecidableEq κ] in

theorem outcome_probabilities_sum (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hM : (∑ k,(M k)ᴴ*M k)=1) : ∑ k,outcomeProbability M ρ k=ρ.trace.re := by
  sorry

omit [Fintype κ] [DecidableEq κ] in

theorem normalized_positive_outcome (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (k : κ) (hp : 0 < outcomeProbability M ρ k) :
    (outcomeNormalized M ρ k).PosSemidef ∧ (outcomeNormalized M ρ k).trace=1 := by
  sorry
end HeatCeiling
end

section
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace HeatCeiling
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def marginalA (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  ∑ j : β,ρ.submatrix (fun i => (i,j)) (fun i => (i,j))

def marginalB (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  ∑ i : α,ρ.submatrix (fun j => (i,j)) (fun j => (i,j))

theorem quantum_entropy_subadditive (ρ : Matrix (α × β) (α × β) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    densityEntropy ρ ≤ densityEntropy (marginalA ρ)+densityEntropy (marginalB ρ) := by
  sorry

def resetStateA (ρ : Matrix (α × β) (α × β) ℂ) (a : α) :
    Matrix (α × β) (α × β) ℂ :=
  fun ij kl => if ij.1=a ∧ kl.1=a then marginalB ρ ij.2 kl.2 else 0

theorem quantum_reset_entropy_charge (ρ : Matrix (α × β) (α × β) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace=1) (a : α) :
    densityEntropy ρ-densityEntropy (resetStateA ρ a) ≤ Real.log (Fintype.card α:ℝ) := by
  sorry
end HeatCeiling
end

section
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
  sorry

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
  sorry
end HeatCeiling
end
