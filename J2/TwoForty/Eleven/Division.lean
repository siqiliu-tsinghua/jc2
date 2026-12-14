module

public import J2.TwoForty.Eleven.System

/-! # Recovering the first four rows by division at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

variable {R : Type*} [CommRing R] {f g h k l t : Seq R} {m i j : ℕ}

def EqualAt (m : ℕ) (P Q : Four R) : Prop :=
  (∀ i ≤ m, P.a i = Q.a i) ∧ (∀ i ≤ m, P.b i = Q.b i) ∧
  (∀ i ≤ m, P.c i = Q.c i) ∧ (∀ i ≤ m, P.d i = Q.d i)

omit [CommRing R] in
theorem EqualAt.trans {P Q T : Four R} (a : EqualAt m P Q) (b : EqualAt m Q T) : EqualAt m P T :=
  ⟨fun i h => (a.1 i h).trans (b.1 i h),
    fun i h => (a.2.1 i h).trans (b.2.1 i h),
    fun i h => (a.2.2.1 i h).trans (b.2.2.1 i h),fun i h => (a.2.2.2 i h).trans (b.2.2.2 i h)⟩

omit [CommRing R] in
theorem EqualAt.symm {P Q : Four R} (a : EqualAt m P Q) : EqualAt m Q P :=
  ⟨fun i h => (a.1 i h).symm,fun i h => (a.2.1 i h).symm,
    fun i h => (a.2.2.1 i h).symm,fun i h => (a.2.2.2 i h).symm⟩

theorem conv_equal (a : ∀ i ≤ m, f i = g i) (b : ∀ i ≤ m, h i = k i) (hi : i ≤ m) :
    conv f h i = conv g k i := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [a j (by omega),b _ (by omega)]

theorem EqualAt.times {P Q U V : Four R} (a : EqualAt m P Q) (b : EqualAt m U V) :
    EqualAt m (times 1 P U) (times 1 Q V) := by
  unfold EqualAt
  simp only [AtEleven.times]
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · exact conv_equal a.1 b.1 hi
  · rw [conv_equal a.1 b.2.1 hi,conv_equal a.2.1 b.1 hi]
  · rw [conv_equal a.1 b.2.2.1 hi,conv_equal a.2.1 b.2.1 hi,conv_equal a.2.2.1 b.1 hi]
  · rw [conv_equal a.1 b.2.2.2 hi,conv_equal a.2.1 b.2.2.1 hi,conv_equal a.2.2.1 b.2.1 hi,
      conv_equal a.2.2.2 b.1 hi]

theorem conv_solve (h₀ : f 0 = 1) (he : ∀ i ≤ m, conv f g i = h i) :
    ∀ i ≤ m, solve f h i = g i := by
  suffices ∀ n i, i ≤ m → i < n → divide f h n i = g i from
    fun i hi => this (i+1) i hi (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i hi hin
    simp only [divide]
    rw [← he i hi,conv,← Finset.sum_range_reflect,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.sub_zero,h₀,one_mul]
    have hh : (∑ j ∈ Finset.range i, f (i-j)*g (i-(i-j))) =
        ∑ j ∈ Finset.range i, f (i-j)*divide f h n j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [ih j (by omega) (by omega),Nat.sub_sub_self (by omega)]
    rw [hh]; ring

theorem quotient_ok {P Q U : Four R} (h₀ : P.a 0 = 1) (ht : EqualAt m (times 1 P U) Q) :
    EqualAt m (quotient 1 P Q) U := by
  have a := conv_solve (f := P.a) (g := U.a) h₀ ht.1
  let B := solve P.a (fun i => Q.b i-conv P.b (solve P.a Q.a) i)
  have b : ∀ i ≤ m, B i = U.b i := by
    apply conv_solve h₀
    intro i hi
    rw [← ht.2.1 i hi,conv_equal (f := P.b) (fun j _ => rfl) a hi]
    exact (add_sub_cancel_right _ _).symm
  let C := solve P.a (fun i => Q.c i-10*1*conv P.b B i-conv P.c (solve P.a Q.a) i)
  have c : ∀ i ≤ m, C i = U.c i := by
    apply conv_solve h₀
    intro i hi
    rw [← ht.2.2.1 i hi,conv_equal (f := P.b) (fun j _ => rfl) b hi,
      conv_equal (f := P.c) (fun j _ => rfl) a hi]
    simp only [times]; ring
  refine ⟨a,b,c,?_⟩
  change ∀ i ≤ m, solve P.a (fun j => Q.d j-12*conv P.b C j-12*conv P.c B j-
    conv P.d (solve P.a Q.a) j) i = U.d i
  apply conv_solve h₀
  intro i hi
  rw [← ht.2.2.2 i hi,conv_equal (f := P.b) (fun j _ => rfl) c hi,
    conv_equal (f := P.c) (fun j _ => rfl) b hi,conv_equal (f := P.d) (fun j _ => rfl) a hi]
  simp only [times]; ring

end J2.TwoForty.AtEleven
