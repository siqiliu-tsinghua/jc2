module

public import J2.ThreeEightyFour.AtlasNineLift
import J2.Approx.Root

/-! # Keeping the width eleven-thirds window at the double root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

abbrev light := inward 11 3

def Light (R G : Plane K) (v : K) : Prop :=
  ∃ (t : K) (W : Plane K), t^4 = v ∧ border W = Polynomial.X + Polynomial.C t ∧
    Bound light (subst (x K*W) (W^4) R) (-44) ∧
    Bound light (subst (x K*W) (W^4) G) (-66)

theorem light_shift {l : ℕ} (p : Shifts r s l k (center v P) (center v Q) U V) :
    ∃ W, border W = Polynomial.X + Polynomial.C v ∧
      subst (x K) W P = U ∧ subst (x K) W Q = V := by
  induction p with
  | refl => exact ⟨y K+C v,by simp,rfl,rfl⟩
  | push _ t _ _ _ ih =>
    obtain ⟨W,hW,rfl,rfl⟩ := ih
    exact ⟨_,(border_shear W t.ap _).trans hW,by rw [subst_subst,subst_x],
      by rw [subst_subst,subst_x]⟩

theorem light_disk (ho : onDisk R = y K^m*P)
    (hw : Bound light (subst (x K) W P) A) :
    Bound light (subst (x K*W) (W^4) R) A := by
  have he := congrArg (subst (x K) W) ho
  rw [onDisk,subst_subst,map_mul,subst_x,subst_y,map_pow,subst_y,map_mul,map_pow,subst_y] at he
  rw [he]
  have hl : Bound light (W^m) 0 := nonpos (W^m) 11 3
  simpa only [zero_add] using hl.mul hw

theorem Stage.light [CharZero K] [IsAlgClosed K]
    (h : Stage P Q f L J [4,2]) (p : Places f L z v)
    (hr : onDisk R = y K^16*P) (hg : onDisk G = y K^24*Q) : Light R G (v^4) := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart p.light (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 11 3) rfl
  obtain ⟨W,hW,rfl,rfl⟩ := light_shift path
  exact ⟨v,W,rfl,hW,light_disk hr t.first,light_disk hg t.second⟩

end J2.ThreeEightyFour.Atlas
