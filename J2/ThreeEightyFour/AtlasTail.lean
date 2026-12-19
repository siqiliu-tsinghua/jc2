module

public import J2.ThreeEightyFour.AtlasQuartics
public import J2.Coefficients.Plane

/-! # The free terms below the two prescribed faces -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

def tail7 (r b a c d f g : K) :=
  x K*(C r*y K^2+C b*y K+C a)+C c*y K^3+C d*y K^2+C f*y K+C g

theorem tail7_eq (hp : Bound (dir 1 1) P 3) (ha : Bound (axis 0) P 1) :
    P = tail7 (entry P 1 2) (entry P 1 1) (entry P 1 0) (entry P 0 3)
      (entry P 0 2) (entry P 0 1) (entry P 0 0) := by
  let L : Finset Exponent := {idx 1 2,idx 1 1,idx 1 0,idx 0 3,idx 0 2,idx 0 1,idx 0 0}
  have sub : P.support ⊆ L := by
    intro m hm
    have hd := hp m hm
    have hx := ha m hm
    rw [wt_dir] at hd
    rw [wt_axis] at hx
    rw [← idx_eta m]
    simp only [L,Finset.mem_insert,Finset.mem_singleton,idx_eq_iff]
    omega
  have hs : P = ∑ m ∈ L, monomial m (P.coeff m) := by
    refine P.as_sum.trans (Finset.sum_subset sub ?_)
    intro m _ hm
    rw [notMem_support_iff.mp hm,map_zero]
  refine hs.trans ?_
  simp [L,Finset.sum_insert,idx_eq_iff,monomial_pair,tail7,entry]
  ring

theorem Cap.drop {ω : Weight} (h : Cap ω P A Q) : Bound ω (P-Q) (A-1) :=
  h.head ▸ h.bound.remainder

theorem two_faces (h : Cap (dir 1 1) P 4 Q) (u : Cap (axis 0) P 2 R)
    (hs : Bound (dir 1 1) (F-Q) 3) (ht : Bound (axis 0) (F-R) 1) :
    ∃ r b a c d f g, P = F+tail7 r b a c d f g := by
  have hd := h.drop.sub hs
  have ha := u.drop.sub ht
  rw [sub_sub_sub_cancel_right] at hd ha
  exact ⟨_,_,_,_,_,_,_,by rw [← tail7_eq hd ha,add_sub_cancel]⟩

end J2.ThreeEightyFour.Atlas
