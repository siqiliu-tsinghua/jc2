module

public import J2.TripleSixteen.End
public import J2.PairColumns.Only
public import J2.Path.UniqueCenter

/-! # Three vanishing tests with an extra horizontal root of order four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

open PairColumns TripleSixteen

theorem fiveTriples (g : Routed P Q H z 3 4 64 16 60 16 4 1 4 3 3 ⟨60,4,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨T,w⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,hf,hs⟩ := PairColumns.series h (w.minimal.horizontal w.left)
    (by decide) (e := 8) rfl
  have hm := multiplicities h
  have hz (j : ℕ) (hj : j < 3) (hb : Below P Q (3*16) j) :
      NullResidue P (y K^j*Q) (3*16) := by
    refine PairColumns.only w hb hs ?_ (by decide) (k := 4) (by decide) (by decide)
      (i := 5) (N := 40) (by decide) (by omega) ?_
    · intro t ht
      have hh := Cover.two_orders w.ne ht
      rw [w.degree,w.order_zero g.centered] at hh
      change (row T).rootMultiplicity t+60 ≤ 64 at hh
      exact (Nat.mul_le_mul (show j+1 ≤ 3 by omega) (show (row T).rootMultiplicity t ≤ 4
        by omega)).trans_lt (by decide)
    intro B W hw
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [slice_coeff]
    exact early hf hm (by decide) hi ⟨_,_,hw,rfl⟩
  have hw (j : ℕ) (hj : j < 3) : Test U V (3*16) 40 5 j := by
    have hb : Below P Q (3*16) j := by
      induction j with
      | zero => exact Below.start
      | succ j ih => exact Below.succ (ih (by omega)) (hz j (by omega) (ih (by omega)))
    exact Test.plain (hs.read (hz j hj hb) (by decide) w.top_orders.1 (by decide))
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  obtain ⟨_,hM,hV⟩ := zero_moments hf hm hw
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  obtain ⟨n,A,B,L,T,c,hn,hm'⟩ := collect hf hm hM hV
    ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩ (by omega)
  obtain ⟨R,hR,A,H,L,D,T,J,s,hv,hm,hd,he⟩ := hm'.reduce
  rcases hn with rfl|rfl
  · exact Four.impossible s hv hm (by omega) he
  rcases (by omega : T.natDegree = 0 ∨ T.natDegree = 1) with ht|ht
  · exact Five.impossible s hv hm ht he
  exact Linear.impossible s hv hm ht he

end J2.ThreeTwentyThree
