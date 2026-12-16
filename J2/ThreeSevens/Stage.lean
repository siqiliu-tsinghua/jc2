module

public import J2.PowerTrace.Side
public import J2.Path.SideOrbits

/-! # The three sevenfold centres share index ninety -/

@[expose] public section
noncomputable section
namespace J2.ThreeSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H L U V T : Plane K} {f F g : K[X]} {J w z v a b : K}

structure Stage (P Q R : Plane K) (f : K[X]) (J : K) : Prop
    extends Data 2 3 21 7 21 11 P Q R f J where
  root : f.rootMultiplicity 0 = 7
  masses : ∀ t : K, 0 < f.rootMultiplicity t → f.rootMultiplicity t = 7
  common : Index 2 3 21 98 P Q f 90

def lower (p : K) (n : ℕ) (P : Plane K) :=
  MvPolynomial.C p*focus 2 1 n P

theorem start (g : Branch P Q H z 105 2 3 21 7 7 2 7 5 2)
    {m : ℕ} (h : PositiveSide P Q L 2 3 105 84 21 21 7 9 2 m 21 7)
    (ho : Orbits (GD.unitLeading (col L)) F 2 7) (hm : Opposite.masses F = [7]) :
    ∃ U V R : Plane K, ∃ J J' a b : K, Stage U V R (GD.unitLeading (col L)) J ∧
      Bound (inward 2 1) U (-28) ∧ Bound (inward 2 1) V (-42) ∧ a ≠ 0 ∧
      Face 2 3 7 5 7 (lower a 14 U) (lower b 21 V) (GD.unitLeading (col H)) J' := by
  obtain ⟨α,β,R,J,ha,hb,hf⟩ := h.full_coordinates (γ := 11) rfl rfl (by decide)
  obtain ⟨p,q,J',hp,hq,hg⟩ := Cover.face_coordinates g
  have hu : Bound (mixed 9 2) P ↑(2*21:ℕ) := h.first.bound
  have hv : Bound (mixed 9 2) Q ↑(3*21:ℕ) := h.second.bound
  obtain ⟨hU,hU'⟩ := hu.cover_gap α (v := 1) (w := 7) (d := 2) (F := 14) (m := 14)
    g.leading_left.bound rfl rfl
  obtain ⟨hV,hV'⟩ := hv.cover_gap β (v := 1) (w := 7) (d := 2) (F := 21) (m := 21)
    g.leading_right.bound rfl rfl
  let A := MvPolynomial.C α*reindex (mixed 9 2) 42 1 P
  let B := MvPolynomial.C β*reindex (mixed 9 2) 63 1 Q
  have hg' : Face 2 3 7 5 7 (lower (p/α) 14 A) (lower (q/β) 21 B)
      (GD.unitLeading (col H)) J' := by
    unfold lower focus A B
    erw [hU',hV']
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,div_mul_cancel₀ _ ha,
      div_mul_cancel₀ _ hb]
    exact hg
  have h₀ := ho.order_zero
  have hm' (x : K) (hx : 0 < (GD.unitLeading (col L)).rootMultiplicity x) :
      (GD.unitLeading (col L)).rootMultiplicity x = 7 := by
    by_cases ht : x = 0
    · rwa [ht]
    rw [ho.order ht] at hx ⊢
    have := (Opposite.masses_mem F).mpr ⟨_,(GD.root_mem ho.ne).mpr hx,rfl⟩
    simpa [hm] using this
  obtain ⟨i,hi⟩ := index hf.toFace (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  obtain ⟨x,_,hx',_⟩ := Cover.orbit g
  have hx := hx' x rfl
  have ht := hg'.raw_column (div_ne_zero hp ha) (div_ne_zero hq hb) (by decide)
    (z := x) (by rw [hx]; decide) (by rw [hx]; decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he,hj⟩ := hi.descend (a := 2) (b := 1) (c := 7) h₀ (by rw [hc]; exact .refl)
    (by decide) rfl (by decide) hU hV ht hg'.degree
  rw [hj.last (z := x) (by rw [hx]; decide)] at he
  have hh : i = 90 := by omega
  subst i
  exact ⟨_,_,R,_,_,_,_,⟨hf,h₀,hm',hi⟩,hU,hV,div_ne_zero hp ha,hg'⟩

end J2.ThreeSevens
