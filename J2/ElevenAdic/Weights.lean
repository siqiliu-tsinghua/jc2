module

public import J2.ElevenAdic.Shift
public import J2.Good.Initial

/-! # Two edge scales for the angular equation and weights for the three remaining amplitudes -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

/-- At index ten the common denominator of the two edge widths and the shear is six. -/
def west (j : ℕ) := if j = 10 then 6 else 1
def east (j : ℕ) := if j = 10 then 8 else 1
def height (j k : ℕ) := (j+k-1)*west j
def amplitude (j : ℕ) := if j = 10 then 24 else 2
def shear (j : ℕ) := if j = 10 then 27 else 2
def coupling (j : ℕ) := if j = 2 then 12 else 0
def cutoff (j : ℕ) := if j = 10 then 67 else 7
def wt (j n i : ℕ) := (n-i)*west j+(i-n)*east j

theorem wt_self (j n : ℕ) : wt j n n = 0 := by simp [wt]

theorem wt_pos (j : ℕ) : 0 < wt j n i ↔ i ≠ n := by
  unfold wt west east
  split <;> omega

theorem Index.precision (h : Index j k) : cutoff j ≤ height j k := by cases h <;> decide

theorem Index.low (h : Index j k) : 0 < height j k := by cases h <;> decide

theorem Index.high (h : Index j k) :
    (29-j-k)*east j ≤ height j k := by cases h <;> decide

theorem Index.step (h : Index j k) :
    0 < west j ∧ west j ≤ east j := by cases h <;> decide

abbrev Slot := ℕ ⊕ ℕ ⊕ Fin 4

def weight (j k : ℕ) : Slot → ℕ
  | .inl i => wt j j i
  | .inr (.inl i) => wt j k i
  | .inr (.inr i) => ![amplitude j,shear j,2*amplitude j,height j k] i

def Normal.entry (s : Normal O j k) : Slot → O
  | .inl i => (shift s.f).coeff i
  | .inr (.inl i) => (shift s.g).coeff i
  | .inr (.inr i) =>
    ![s.N.coeff 25 - (coupling j:O)*(shift s.f).coeff (j+1),s.c,s.d,29] i

def support : Finset Slot :=
  (Finset.range 12).disjSum ((Finset.range 19).disjSum Finset.univ)

theorem Normal.outside (s : Normal O j k) (l : Slot) (hl : l ∉ support) : s.entry l = 0 := by
  rcases l with i|i|i <;> simp [support] at hl
  · exact coeff_eq_zero_of_natDegree_lt ((shift_bound s.f).trans_lt
      (s.system.df.trans_lt (show 11 < i by omega)))
  · exact coeff_eq_zero_of_natDegree_lt ((shift_bound s.g).trans_lt
      (s.dg.trans_lt (show 18 < i by omega)))

theorem Normal.small [CharP (ResidueField O) 29] (s : Normal O j k) (l : Slot)
    (hl : 0 < weight j k l) : red (s.entry l) = 0 := by
  rcases l with i|i|i
  · rw [weight,wt_pos] at hl
    rw [entry,pivot _ s.rf,ite_eq_right hl]
  · rw [weight,wt_pos] at hl
    rw [entry,pivot _ s.rg,ite_eq_right hl]
  fin_cases i
  · change red (s.N.coeff 25 - (coupling j:O)*(shift s.f).coeff (j+1)) = 0
    rw [map_sub,s.rn,map_mul,pivot _ s.rf,ite_eq_right (by omega),mul_zero,sub_zero]
  · exact s.rc
  · exact s.rd
  · change red 29 = 0
    rw [map_ofNat]
    exact CharP.cast_eq_zero E 29

structure Zoom (O : ValuationSubring K) (j k : ℕ) where
  s : Normal O j k
  ρ : O
  v : Slot → O
  nz : ρ ≠ 0
  rz : residue O ρ = 0
  data : ∀ i, s.entry i = ρ^(weight j k i)*v i
  spot : ∃ i, 0 < weight j k i ∧ v i = 1

theorem Normal.zoom [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 29]
    (s : Normal O j k) : Nonempty (Zoom O j k) := by
  have h₀ : s.entry (.inr (.inr 3)) ≠ 0 := (by norm_num : (29:O) ≠ 0)
  obtain ⟨ρ,v,hρ,hr,h,h₁⟩ := initial_on s.entry (weight j k) support s.outside s.small
    ⟨.inr (.inr 3),s.index.low,h₀⟩
  exact ⟨⟨s,ρ,v,hρ,hr,h,h₁⟩⟩

namespace Zoom

variable (h : Zoom O j k)

def F (i : ℕ) := h.v (.inl i)
def G (i : ℕ) := h.v (.inr (.inl i))
def param (i : Fin 4) := h.v (.inr (.inr i))

theorem first (i : ℕ) :
    (shift h.s.f).coeff i = h.ρ^wt j j i*h.F i := h.data (.inl i)

theorem second (i : ℕ) :
    (shift h.s.g).coeff i = h.ρ^wt j k i*h.G i := h.data (.inr (.inl i))

theorem source : (29:O) = h.ρ^height j k*h.param 3 := h.data (.inr (.inr 3))

theorem last : h.s.N.coeff 25 = h.ρ^amplitude j*h.param 0 +
    (coupling j:O)*(shift h.s.f).coeff (j+1) :=
  sub_eq_iff_eq_add.mp (h.data (.inr (.inr 0)))

theorem linear : h.s.c = h.ρ^shear j*h.param 1 := h.data (.inr (.inr 1))

theorem square : h.s.d = h.ρ^(2*amplitude j)*h.param 2 := h.data (.inr (.inr 2))

theorem contradiction (hu : ∀ i, i ≠ j → red (h.F i) = 0)
    (hv : ∀ i, i ≠ k → red (h.G i) = 0) (hp : ∀ i, red (h.param i) = 0) : False := by
  obtain ⟨l,hl,he⟩ := h.spot
  have hz : red (h.v l) = 0 := by
    rcases l with i|i|i
    · exact hu _ ((wt_pos j).mp hl)
    · exact hv _ ((wt_pos j).mp hl)
    · exact hp i
  rw [he,map_one] at hz
  exact one_ne_zero hz

end Zoom

end J2.ElevenAdic
