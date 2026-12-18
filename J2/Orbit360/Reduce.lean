module

public import J2.Orbit360.System
public import J2.Orbit360.Positive

/-! # Reduction of the entire angular system and its visible slots -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

open Good IsLocalRing
variable {O : ValuationSubring K} {α β a b : K} {α₀ β₀ : ResidueField O}

variable {τ : ℕ → ResidueField O}

theorem red_value (h : ∀ i, Red O (σ i) (τ i)) (m : ℕ) :
    Red O (value σ m) (value τ m) := by
  rw [value,value]
  split
  · exact Red.zero _
  generalize m.primeFactorsList = li
  induction li with
  | nil => exact Red.one _
  | cons i _ ih => exact (h i).mul ih

theorem red_row (h : ∀ i, Red O (σ i) (τ i)) (r : Row) :
    Red O (rowValue σ r) (rowValue τ r) := by
  induction r with
  | nil => exact Red.zero _
  | cons t r ih =>
    simp only [rowValue,List.map_cons,List.sum_cons] at ih ⊢
    exact (((Red.int _ _).mul (red_value h _)).mul (red_value h _)).add ih

structure Reduced (O : ValuationSubring K) (F : K[X]) (U : Plane K) (J : K)
    (δ : ResidueField O) (τ : ℕ → ResidueField O) : Prop where
  solution : Solution τ system
  angle : Orbit360.angle (value τ key) = 0
  jac : Red O J (value τ Board.jac)
  base : ∀ n ≤ 4, ∃ φ, Red O (F.coeff n) φ ∧ value τ (fi n) = φ*δ^n
  first : ∀ n ≤ 4, ∀ t, Red O (entry U n 3) t → value τ (ui n 3) = t*δ^n
  unit : δ ≠ 0 ∨ ∃ i, 50 ≤ i ∧ i < 250 ∧ active i = true ∧ value τ (label i) = 1

variable [CharZero K] [IsAlgClosed K]

theorem reduce (h : Profile E G U L A J F D) (hl : Lead E G J z p e) (hf : F.coeff 0 = 1)
    (O : ValuationSubring K) [CharP (ResidueField O) 19] (hb : ∀ n, F.coeff n ∈ O) :
    ∃ δ τ, Reduced O F U J δ τ := by
  obtain ⟨δ,hδ,hc,hu⟩ := fit _ (h.head hf hl O) (by intro t ht; rw [data,ite_eq_left ht])
  obtain ⟨t,ht⟩ := Red.exists_of_mem hδ
  obtain ⟨h',hl',hf'⟩ := radial h hl hf δ
  let d := data (dilate δ 1 1 E) (dilate δ 1 1 G) (dilate δ 1 1 U)
    (dilate δ 1 1 L) (dilate δ 1 1 A) (Good.dilate δ F) (Good.dilate δ D) J z p e
  have hd (i) : d i ∈ O := by rw [show d i = _ from radial_data δ i]; exact hc _
  choose τ hτ using fun i => Red.exists_of_mem (hd i)
  have hr (i) : Red O (wires d i) (wires τ i) := hτ (decode i)
  have hw : Reads (wires d) _ _ _ _ _ _ _ J z p e := wiring h' z p e
  refine ⟨t,wires τ,fun i j => (red_row hr _).of_eq_zero (hw.input h' hl' hf' i j),?_,?_,?_,?_,?_⟩
  · have hz := red_value hr key
    rw [hw.zv] at hz
    obtain ⟨y,hy,hy'⟩ := reduce_angle O hl.root
    rwa [hz.unique hy]
  · rw [← hw.jv]; exact red_value hr _
  · intro n hn
    have hx := red_value hr (fi n)
    rw [hw.base _ hn,Good.coeff_dilate] at hx
    obtain ⟨b,hb'⟩ := Red.exists_of_mem (hb n)
    exact ⟨b,hb',hx.unique (hb'.mul (ht.pow n))⟩
  · intro n hn y hy
    have hx := red_value hr (ui n 3)
    rw [hw.first _ hn _ le_rfl,entry_dilate] at hx
    simp only [one_pow,mul_one,one_mul] at hx
    rw [mul_comm] at hx
    exact hx.unique (hy.mul (ht.pow n))
  rcases hu with rfl|⟨i,hi,hj,hi'⟩
  · exact .inl (by rw [ht.unique (Red.one _)]; exact one_ne_zero)
  have h₁ : d i = 1 := (radial_data δ i).trans hi'
  have h₂ : active i = true := used h' hi hj h₁
  refine .inr ⟨i,hi,hj,h₂,?_⟩
  have h₃ := hτ i
  rw [h₁] at h₃
  unfold wires
  rw [value_label _ (by omega)]
  exact h₃.unique (Red.one _)

end Board

end J2.Orbit360
