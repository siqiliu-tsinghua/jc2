module

public import J2.AxisEight.Frobenius
public import J2.Good.Horner

/-! # The trace obstruction to the sum of the squared parameters -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Good IsLocalRing Polynomial

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

variable {ι : Type*} {S : Finset ι} {r : ι → K}

theorem trace_obstruction [CharP K 53] (hc : S.card ≤ 26)
    (hr : ∀ i ∈ S, quintic (r i) = 0) (hs : ∑ i ∈ S, r i^2 = -12) : False := by
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  have hf (n : ℕ) : ∑ i ∈ S, r i^(2*53^n) = -12 := by
    have he := congrArg (iterateFrobenius K 53 n) hs
    rw [map_sum,map_neg,map_ofNat] at he
    simpa only [iterateFrobenius_def,← pow_mul] using he
  have ht := Finset.sum_eq_zero (s := S) (f := fun i =>
    4*(r i^2+r i^(2*53^1)+r i^(2*53^2)+r i^(2*53^3)+r i^(2*53^4))+3)
      (fun i hi => trace53 (hr i hi))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    hs,hf] at ht
  have hp : (53:K) = 0 := by simpa using CharP.cast_eq_zero K 53
  have hd : 53 ∣ 3*S.card+25 := by
    rw [← CharP.cast_eq_zero_iff K 53,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    linear_combination ht + 5*hp
  omega

theorem quintic_val (a : K) : Check.Horner.val a [27,0,45,15,15,10] = quintic a := by
  norm_num [Check.Horner.val,quintic]
  ring

theorem reduce53 (A : ValuationSubring K) [CharP (ResidueField A) 53] (hx : quintic a = 0) :
    ∃ t, Red A a t ∧ quintic t = 0 := by
  have hn : Check.Horner.val (0:ResidueField A) [27,0,45,15,15,10].reverse ≠ 0 := by
    have hh : (10:ResidueField A) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff (ResidueField A) 53 10).not.mpr (by decide)
    norm_num [Check.Horner.val,List.reverse_cons]
    exact hh
  obtain ⟨t,ht,he⟩ := Check.Horner.reduce_root (A := A) ((quintic_val a).trans hx) hn
  exact ⟨_,ht,(quintic_val t).symm.trans he⟩

theorem sum_red {A : ValuationSubring K} {s : ι → ResidueField A}
    (h : ∀ i ∈ S, Red A (r i) (s i)) : Red A (∑ i ∈ S, r i) (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Red.zero A
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem impossible [CharZero K] (hc : S.card ≤ 26)
    (hr : ∀ i ∈ S, quintic (r i) = 0) (hs : ∑ i ∈ S, r i^2 = -12) : False := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 53)
  have hx (i : ι) (hi : i ∈ S) := reduce53 A (hr i hi)
  choose! s hs' ht using hx
  have hh := sum_red (r := fun i => r i^2) (s := fun i => s i^2) (S := S)
    (fun i hi => (hs' i hi).pow 2)
  rw [hs] at hh
  have h₀ : Red A (-12:K) (-12) := by simpa using (Red.nat A 12).neg
  exact trace_obstruction hc ht (hh.unique h₀)

end J2.AxisEight
