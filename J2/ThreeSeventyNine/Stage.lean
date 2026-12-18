module

public import J2.PowerTrace.Side
public import J2.Path.SideOrbits
public import J2.Residue.Descend

/-! # The index at the side of slope six is ninety -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H L U V T : Plane K} {f F g : K[X]} {J w z v a b : K}

structure Stage (P Q R : Plane K) (f : K[X]) (J : K) : Prop
    extends Data 2 3 21 5 21 7 P Q R f J where
  root : f.rootMultiplicity 0 = 7
  masses : ∀ t : K, 0 < f.rootMultiplicity t → f.rootMultiplicity t = 7 ∨ f.rootMultiplicity t = 14
  common : Index 2 3 21 100 P Q f 90

def lower (p : K) (n : ℕ) (P : Plane K) :=
  MvPolynomial.C p*focus 5 2 n P

theorem start (g : Branch P Q H z 126 2 3 21 7 7 2 7 5 2)
    {m : ℕ} (h : PositiveSide P Q L 2 3 126 105 21 21 7 6 1 m 21 5)
    (ho : Orbits (GD.unitLeading (col L)) F 1 7)
    (hm : Opposite.masses F = [7,7] ∨ Opposite.masses F = [14]) :
    ∃ U V R : Plane K, ∃ J J' a b : K, Stage U V R (GD.unitLeading (col L)) J ∧
      Bound (inward 5 2) U (-70) ∧ Bound (inward 5 2) V (-105) ∧ a ≠ 0 ∧
      Face 2 3 7 5 7 (lower a 14 U) (lower b 21 V) (GD.unitLeading (col H)) J' := by
  obtain ⟨α,β,R,J,ha,hb,hf⟩ := h.full_coordinates (γ := 7) rfl rfl (by decide)
  obtain ⟨p,q,J',hp,hq,hg⟩ := Cover.face_coordinates g
  have hu : Bound (mixed 6 1) P ↑(2*21:ℕ) := h.first.bound
  have hv : Bound (mixed 6 1) Q ↑(3*21:ℕ) := h.second.bound
  obtain ⟨hU,hU'⟩ := hu.cover_gap α (v := 2) (w := 7) (d := 5) (F := 14) (m := 14)
    g.leading_left.bound rfl rfl
  obtain ⟨hV,hV'⟩ := hv.cover_gap β (v := 2) (w := 7) (d := 5) (F := 21) (m := 21)
    g.leading_right.bound rfl rfl
  let A := MvPolynomial.C α*reindex (mixed 6 1) 42 1 P
  let B := MvPolynomial.C β*reindex (mixed 6 1) 63 1 Q
  have hg' : Face 2 3 7 5 7 (lower (p/α) 14 A) (lower (q/β) 21 B)
      (GD.unitLeading (col H)) J' := by
    unfold lower focus A B
    erw [hU',hV']
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,div_mul_cancel₀ _ ha,
      div_mul_cancel₀ _ hb]
    exact hg
  have h₀ := ho.order_zero
  have hm' (x : K) (hx : 0 < (GD.unitLeading (col L)).rootMultiplicity x) :
      (GD.unitLeading (col L)).rootMultiplicity x = 7 ∨ (GD.unitLeading (col L)).rootMultiplicity x = 14 := by
    by_cases ht : x = 0
    · exact .inl (by rwa [ht])
    rw [ho.order ht] at hx ⊢
    have := (Opposite.masses_mem F).mpr ⟨_,(GD.root_mem ho.ne).mpr hx,rfl⟩
    rcases hm with h|h <;> simp [h] at this ⊢ <;> omega
  obtain ⟨i,hi⟩ := index hf.toFace (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  obtain ⟨x,_,hx',_⟩ := Cover.orbit g
  have hx := hx' x rfl
  have ht := hg'.raw_column (div_ne_zero hp ha) (div_ne_zero hq hb) (by decide)
    (z := x) (by rw [hx]; decide) (by rw [hx]; decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he,hj⟩ := hi.descend (a := 5) (b := 2) (c := 5) h₀ (by rw [hc]; exact .refl)
    (by decide) rfl (by decide) hU hV ht hg'.degree
  rw [hj.last (z := x) (by rw [hx]; decide)] at he
  have hh : i = 90 := by omega
  subst i
  exact ⟨_,_,R,_,_,_,_,⟨hf,h₀,hm',hi⟩,hU,hV,div_ne_zero hp ha,hg'⟩


theorem Stage.seven (h : Stage P Q R f J) (hx : 0 < f.rootMultiplicity z) :
    f.rootMultiplicity z = 7 := by
  rcases h.masses z hx with he|he
  · exact he
  obtain ⟨U,V,a,b,d,e,path,g,t,u,heq|⟨hlt,H,s,hm⟩⟩ := (h.chart he (by decide)).resolve
  · exact absurd (g.gridEnd t u heq (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨_,_,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  obtain ⟨x,m,step,hx,hc⟩ := g.descend t u hlt s hm
  obtain ⟨_,n,hn,hh⟩ := h.common.split he path g t u s (w := x)
    (by rw [hx]; exact hc.kp) (by rw [hx]; exact step.smaller)
  have ht : (live 2 3 21 5 14 0 1 14).all (fun p =>
      decide (21*((2+3)*p.d-p.e) < 90*p.d)) = true := by decide +kernel
  have hlt' : 21*((2+3)*d-e) < 90*d := of_decide_eq_true (List.all_eq_true.mp ht _ hl)
  have := hh.bound
  omega

end J2.ThreeSeventyNine
