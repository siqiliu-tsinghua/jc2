module

public import J2.Approx.Contact
public import J2.OneForty.Positions

/-!
# The two light clusters and two conjugate descendants at degree 150

The contradiction uses only finite weighted faces. No analytic estimate
on branches or choice of a series expansion is needed.
-/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {f : Polynomial K} {a t w : K}

theorem three_orders (hf : f ≠ 0) (hat : a ≠ t) (haw : a ≠ w) (htw : t ≠ w) :
    f.rootMultiplicity a + f.rootMultiplicity t + f.rootMultiplicity w ≤ f.natDegree := by
  obtain ⟨L,hL,hl⟩ := order_factor hf w
  have hn : L ≠ 0 := fun he => hl (by rw [he,eval_zero])
  have hp := pow_ne_zero (f.rootMultiplicity w) (X_sub_C_ne_zero w)
  have ho {z : K} (hz : z ≠ w) : f.rootMultiplicity z = L.rootMultiplicity z := by
    rw [hL,rootMultiplicity_mul (mul_ne_zero hp hn),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hz]),zero_add]
  have hd := congrArg natDegree hL
  rw [natDegree_mul hp hn,natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [ho haw,ho htw,hd,add_comm _ L.natDegree]
  exact Nat.add_le_add_right (other_order hn rfl hat) _

namespace OneFifty

variable [CharZero K] [IsAlgClosed K] {P Q U A B V W S : Plane K} {g : Polynomial K}
  {J z l : K} {q : ℕ}

abbrev child (U : Plane K) := reindex (inward 1 2) (-12) 1 U

theorem impossible_row (h : ErrorRow P q f) (hq : q < 20) (hd : f.natDegree < 10)
    (hf : q+f.natDegree ≤ 20) (hat : a ≠ t) (haw : a ≠ w) (htw : t ≠ w)
    (hA : Contact P a (2*2) 5 1 A) (hB : Contact P t (2*2) 5 1 B)
    (hU : Contact P w (2*6) 1 2 U)
    (hg : g.natDegree = 6) (hb : border (child U) = g^2)
    (hz : z ≠ l) (hV : Contact (child U) z (2*3) 9 2 V)
    (hW : Contact (child U) l (2*3) 9 2 W) : False := by
  have ha := hA.order h (by decide) (by decide)
  have ht := hB.order h (by decide) (by decide)
  have hw := hU.order h (by decide) (by decide)
  have hsum := three_orders h.nz hat haw htw
  have ht' : 1*6 < 2*q := by omega
  obtain ⟨u,L,he,h₁,h₂⟩ := hU.descend h (by decide) (by decide) ht' hg hb
  change ErrorRow (child U) u L at he
  have hv := hV.order he (by decide) (by decide)
  have hw' := hW.order he (by decide) (by decide)
  have hl := other_order he.nz rfl hz
  have hlo : 4 ≤ q := by omega
  interval_cases q <;> omega

theorem impossible (hs : Approx P S 10) (hj : localJac 20 30 P Q = MvPolynomial.C J*x K^46)
    (hn : J ≠ 0) (hp : border P = f^2) (hm : f.Monic) (hd : f.natDegree = 10)
    (hat : a ≠ t) (haw : a ≠ w) (htw : t ≠ w)
    (hA : Contact P a 4 5 1 A) (hB : Contact P t 4 5 1 B) (hU : Contact P w 12 1 2 U)
    (hg : g.natDegree = 6) (hb : border (child U) = g^2)
    (hz : z ≠ l) (hV : Contact (child U) z 6 9 2 V) (hW : Contact (child U) l 6 9 2 W) :
    False := by
  obtain ⟨_,_,h,hq,hf,hr⟩ := hs.row (by decide) hj hn hp hm hd
  exact impossible_row h hq hf hr hat haw htw hA hB hU hg hb hz hV hW

end OneFifty
end J2
