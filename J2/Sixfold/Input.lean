module

public import J2.Sixfold.Profile
public import J2.Cover.Orbit

/-! # Remember both translations at the other end of the double cover -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue Cover OneForty

variable {K : Type*} [Field K] {P Q H : Plane K} {c d a z : K} {e l : ℕ}

def adjust (c d : K) := subst (x K) (y K+C c*x K^3+C d*x K^5)

def RegularAt (P : Plane K) (e : ℕ) (c d : K) :=
  Bound (inward 7 1) (adjust c d P) (-(↑(e:ℕ):ℤ))

theorem originalAt (h : Bound (mixed 7 2) P (↑(e:ℕ))) (v : K) :
    RegularAt (C v*reindex (mixed 7 2) (↑(e:ℕ)) 1 P) e 0 0 := by
  simp only [RegularAt,adjust,map_zero,zero_mul,add_zero,subst_id]
  apply Bound.C_mul
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hn)),wt_mixed]
  omega

theorem RegularAt.shift (h : RegularAt P e c d) (hl : 2 ≤ l) (hz : z = 0 ∨ l ≡ 1 [MOD 2]) :
    RegularAt (subst (x K) (shiftY l z) P) e
      (if l = 3 then c-z else c) (if l = 5 then d-z else d) := by
  unfold RegularAt at *
  rcases hz with rfl|hz
  · simpa [shiftY] using h
  unfold Nat.ModEq at hz
  have hc : subst (x K) (shiftY l z) (adjust c d P) =
      adjust c d (subst (x K) (shiftY l z) P) := by
    simp only [adjust,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
    congr 2
    ring
  rcases (show l = 3 ∨ l = 5 ∨ 7 ≤ l by omega) with rfl|rfl|hh
  · suffices adjust (c-z) d (subst (x K) (shiftY 3 z) P) = adjust c d P from by simpa [this]
    simp only [adjust,shiftY,subst_subst,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    congr 2
    ring
  · suffices adjust c (d-z) (subst (x K) (shiftY 5 z) P) = adjust c d P from by simpa [this]
    simp only [adjust,shiftY,subst_subst,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    congr 2
    ring
  rw [ite_eq_right (by omega),ite_eq_right (by omega),← hc]
  exact h.subst (bound_x _ _) (bound_shiftY (by simp; omega) _)

abbrev Regular (P : Plane K) (e : ℕ) := RegularAt P (e*14)

theorem original (h : Bound (mixed 7 2) P (↑(e*14:ℕ))) (v : K) :
    Regular (C v*reindex (mixed 7 2) (↑(e*14:ℕ)) 1 P) e 0 0 := originalAt h v

theorem Regular.low (h : Regular P e c d) :
    Bound (inward 1 1) P (-(↑(e*2:ℕ):ℤ)) := by
  have hb : Bound (inward 1 1) (adjust c d P) (-(↑(e*2:ℕ):ℤ)) := by
    intro m hm
    have ht := h m hm
    rw [wt_inward] at ht ⊢
    omega
  have he : adjust (-c) (-d) (adjust c d P) = P := by
    simp only [adjust,subst_subst,map_add,map_neg,map_mul,map_pow,subst_x,subst_y,subst_C]
    refine Eq.trans ?_ (subst_id P)
    congr 2
    ring
  rw [← he]
  apply hb.subst (bound_x _ _)
  exact ((bound_y _ _).add ((((bound_x _ _).pow 3).C_mul _).mono (by decide))).add
    ((((bound_x _ _).pow 5).C_mul _).mono (by decide))

structure Side (P : Plane K) (e : ℕ) (a c d : K) : Prop where
  cover : Cyclic P 2 (e*14)
  reg : Regular P e c d
  root : Starts (center a P) (e*6)

theorem Side.start (h : Side P e a c d) (t u : K) : Starts (near a t u P) (e*6) := by
  rw [← at_center]
  exact h.root.shift (by simp)

structure Input (P Q : Plane K) (a c d J : K) : Prop where
  left : Side P 2 a c d
  right : Side Q 3 a c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 28 42 P Q = C J*x K^65

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 56 2 3 42 14 7 2 14 5 6) :
    ∃ (U V : Plane K) (a c d J : K), Input U V a c d J ∧ Profile U V a := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, Regular F 2 p q ∧ Regular G 3 p q)
    (fun b d => ⟨0,0,original h.leading_left.bound b,original h.leading_right.bound d⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨U,V,a,c,d,J,⟨⟨⟨g.left,g.first⟩,h₁,hh.first⟩,⟨⟨g.right,g.second⟩,h₂,hh.second⟩,
    ha,g.axis.jn,g.axis.equation⟩,profile hh⟩

end J2.Sixfold
