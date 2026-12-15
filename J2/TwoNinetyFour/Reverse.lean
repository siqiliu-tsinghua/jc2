module

public import J2.TwoNinetyFour.Cubic
public import J2.Poles.Outer
public import J2.Poles.Face
public import J2.Residue.Select

/-! # The global bound for the reversed fifth power at the fourfold root -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R U V H : Plane K} {f : Polynomial K} {z J : K}

variable [CharZero K] [IsAlgClosed K]

theorem lower (h : Data 2 7 14 6 7 8 P Q R f J) (hz : f.rootMultiplicity z = 4) :
    ∃ A B, Face 2 7 14 6 7 A B f J ∧ Level (dir 1 2) A 14 ∧ Level (dir 1 2) B 49 := by
  have t : Upper 14 49 2 6 P Q (f^2) (f^7) J := by
    refine ⟨h.first,h.second,pow_ne_zero 2 h.monic.ne_zero,pow_ne_zero 7 h.monic.ne_zero,
      by decide,by decide,by rw [natDegree_pow,h.degree],?_,by decide,by decide,
      by norm_num; intros; omega,h.jn,h.equation⟩
    apply not_full_of_order (pow_ne_zero _ h.monic.ne_zero) (z := z)
    · rw [order_pow h.monic.ne_zero,hz]; decide
    · rw [order_pow h.monic.ne_zero,hz,natDegree_pow,h.degree]; decide
  obtain ⟨A,B,hu,_,_,hl,hr⟩ := t.lower (k := 8) (by decide) h.table.first
    (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  exact ⟨A,B,⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,hu.first,
    hu.second,h.jn,hu.equation⟩,hl,hr⟩

theorem reversed (h : Face 2 7 14 6 7 P Q f J)
    (hp : Level (dir 1 2) P 14) (hq : Level (dir 1 2) Q 49)
    (hz : f.rootMultiplicity z = 4) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2)
    (a b c : K) :
    Value (center z Q) (center z (cubic z a b c*P^5)) 28 320 48 0 := by
  have hQ : MonicY Q 49 := by
    refine ⟨hq.axis_of_level (by decide),?_⟩
    have hd : (f^7).natDegree = 49 := by rw [natDegree_pow,h.degree]
    rw [hq.slice_corner,h.second,← hd,Polynomial.coeff_natDegree,
      (h.monic.pow 7).leadingCoeff,map_one]
  have hb : Level (dir 1 2) (x K^1*(cubic z a b c*P^5)) 72 :=
    ((bound_x _ _).pow 1).mul ((cubic_bound z a b c).mul (hp.pow 5))
  obtain ⟨S,ht⟩ := Residue.table hQ (by decide) (γ := 2) (by decide) hq (n := 72) hb
  obtain ⟨T,hT,he⟩ := (ht.forward (1+320)).unpad
  have hh : entry T 48 48 = 0 := by
    rw [← entry_pad T 48 48 1,← he]
    by_contra hn
    have hh := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    change wt _ (idx (48+1) 48) ≤ _ at hh
    rw [wt_dir,idx_left,idx_right] at hh
    norm_num at hh
  have hm : (border Q).rootMultiplicity z = 28 := by
    rw [h.second,order_pow h.monic.ne_zero,hz]
  have hv : PowerSource Q (cubic z a b c*P^5) 98 140 6 :=
    ⟨P,28,5,dvd_mul_left _ _,rfl,h.source.swap⟩
  rw [← hh]
  refine hT.select_power hm (by decide) (by decide) (by decide) hv ?_
  intro t ht _
  rw [h.second,order_pow h.monic.ne_zero]
  have := hl t ht
  constructor <;> omega

end J2.TwoNinetyFour
