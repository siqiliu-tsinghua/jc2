module

public import J2.ThreeNinetyOne.Eleven.Visible
public import J2.ThreeNinetyOne.Eleven.BinaryDerivative

/-! # The first five normalized response coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


variable {q : K[X]}

theorem split_prod (f g : K[X]) (i : ℕ) :
    (f*g).coeff i = f.coeff 0*g.coeff i +
      ∑ k ∈ Finset.range i, f.coeff (k+1)*g.coeff (i-(k+1)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => f.coeff k*g.coeff j),Finset.sum_range_succ',Nat.sub_zero,add_comm]

variable [CharP (ResidueField O) 7]

theorem visible_low (hh : RedPoly O h H) (ht : RedPoly O t T) (h₀ : h.coeff 0 = 1)
    (hv : Visible h t q w d) (i : ℕ) (hi : i < 5) :
    (∃ y, Red O (q.coeff i) y) ∧ Red O (w.coeff i) 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ha : ∀ k ∈ Finset.range i, ∃ y, Red O (q.coeff (i-(k+1))) y := by
      intro k hk
      have := Finset.mem_range.mp hk
      exact (ih _ (by omega : i-(k+1) < i) (by omega)).1
    choose! v hv' using ha
    have hu := red_sum (s := Finset.range i) (u := fun k =>
      h.coeff (k+1)*q.coeff (i-(k+1))) (v := fun k => H.coeff (k+1)*v k)
      fun k hk => (hh.coeff _).mul (hv' k hk)
    have hw := red_sum_zero (O:=O) (s := Finset.range i) (u := fun k =>
      (GD.radial h).coeff (k+1)*w.coeff (i-(k+1))) (by
        intro k hk
        have := Finset.mem_range.mp hk
        simpa only [mul_zero] using (hh.radial.coeff (k+1)).mul
          (ih _ (by omega : i-(k+1) < i) (by omega)).2)
    have he := hv.eqn.coeff (hi.trans_le (by decide : 5 ≤ 12))
    rw [coeff_sub,split_prod,split_prod,h₀,one_mul,radial_coeff,Nat.cast_zero,
      zero_mul,zero_mul,zero_add] at he
    have hq := ((ht.coeff i).add hw).sub hu
    rw [← he,sub_add_cancel,add_sub_cancel_right] at hq
    refine ⟨⟨_,hq⟩,?_⟩
    have hn : (i:ResidueField O)+37 ≠ 0 := by
      rw [← Nat.cast_ofNat,← Nat.cast_add,Ne,CharP.cast_eq_zero_iff _ 7]
      omega
    apply ((Red.ofNat O 7).mul hq).solve ((Red.nat O i).add (Red.ofNat O 37)) hn (hv.rel i)
    rw [show (7:ResidueField O) = 0 from CharP.cast_eq_zero _ 7,mul_zero,zero_mul]

theorem visible_row (hh : RedPoly O h H) (ht : RedPoly O t T) (h₀ : h.coeff 0 = 1)
    (hv : Visible h t q w d)
    (hs : ∀ i : ℕ, i ≤ 2 → Red O ((7:K)⁻¹*(h^6*GD.radial h).coeff (39+i)) (amplitude (39+i))) :
    ∃ (v : ℕ → ResidueField O) (a : ResidueField O),
      (∀ i : ℕ, i ≤ 2 → v (i+2) = a*amplitude (39+i)) ∧
      ∀ i : ℕ, i < 5 → ∑ k ∈ Finset.range (i+1), H.coeff k*v (i-k) = T.coeff i := by
  choose! v hv' using fun i hi => (visible_low hh ht h₀ hv i hi).1
  have hd : ∃ a, Red O d a := by
    have hz : (amplitude (39+0):ResidueField O) ≠ 0 := by
      rw [Nat.add_zero,sevenths.2.1,Ne,CharP.cast_eq_zero_iff _ 7]; decide
    exact ⟨_,(hv' 2 (by decide)).divide (hs 0 (by decide)) hz d
      (by rw [mul_comm]; exact (hv.tail 0).symm)⟩
  obtain ⟨a,ha⟩ := hd
  refine ⟨v,a,fun i hi => (hv' (i+2) (by omega)).eq (ha.mul (hs i hi)) (hv.tail i),?_⟩
  intro i hi
  have he := hv.eqn.coeff (hi.trans_le (by decide : 5 ≤ 12))
  have hc (A B : K[X]) : (A*B).coeff i =
      ∑ k ∈ Finset.range (i+1), A.coeff k*B.coeff (i-k) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j => A.coeff k*B.coeff j)]
  rw [coeff_sub,hc,hc] at he
  have hm := red_sum_zero (O := O) (s := Finset.range (i+1)) (u := fun k =>
    (GD.radial h).coeff k*w.coeff (i-k)) (by
      intro k _
      simpa only [mul_zero] using (hh.radial.coeff k).mul
        (visible_low hh ht h₀ hv (i-k) (by omega)).2)
  have hr := red_sum (s := Finset.range (i+1)) (u := fun k =>
    h.coeff k*q.coeff (i-k)) (v := fun k => H.coeff k*v (i-k))
    fun k _ => (hh.coeff k).mul (hv' (i-k) (by omega))
  simpa only [sub_zero] using (hr.sub hm).eq (ht.coeff i) he

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
