module

public import J2.TwoFiftyTwo.Seventeen.Input
public import J2.ThreeFortyFour.Third
public import J2.Cover.Full

/-! # A third-order minor at the seventeenfold root in degree 342 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Seventeen Minors

variable {K : Type*} [Field K] {P Q R H : Plane K} {F : K[X]} {z J : K}

variable [CharZero K] [IsAlgClosed K]

private theorem large (h : Column 30 4 P Q R F J) : False := by
  have ht : Residue.Table P Q R 60 90 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  let M := forward T 60
  have hv : Values P Q (fun i j => (M j).coeff i) := by
    intro i hi j
    dsimp only
    rw [show M j = slice (T j) (60-1) from rfl,slice_coeff]
    exact h.marked.value ((hT j).forward 100) rfl hi
  obtain ⟨f,g,s,a⟩ := h.marked.site
  have hz (i j) (hj : j ≤ 4) (hi : 3*i < 18+j) : (M j).coeff i = 0 := by
    have hq := (weight_y K j).mul a.q
    have hh : Bound (inward 1 3) (y K^j*Q) (-((1:ℤ)*↑(j+51:ℕ))) := by
      simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,one_mul,neg_add] using hq
    exact (hv i (by omega) j).early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
      a.p hh (by omega) (by omega)
  have h₀ : (M 0).coeff 6 ≠ 0 :=
    (hv.diagonal a (i := 6) (j := 0) (by decide) rfl).trans_ne (mul_ne_zero a.term.unit a.jet.sixth)
  have h₃ : (M 3).coeff 7 ≠ 0 :=
    (hv.diagonal a (i := 7) (j := 3) (by decide) rfl).trans_ne (mul_ne_zero a.term.unit a.jet.seventh)
  exact third_bound h.toData hT hz h₀ h₃

theorem seventeen (b : Routed P Q H z 2 3 84 30 84 30 3 1 6 2 17 ⟨84,3,[]⟩) : False := by
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full b.toBranch (γ := 4) rfl rfl
  have hm := TwoFiftyTwo.seventeen_mark b.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) g.toFace
  exact large ⟨g.translate (z^3),hm.root,hm.light,hm.multiple⟩

end J2.ThreeFortyFour
