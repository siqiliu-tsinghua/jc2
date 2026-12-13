module

public import J2.Check.Modular
public import J2.Good.Specialize

/-! # Kernel verification of modular fractional-power coefficients -/

@[expose] public section
namespace J2.Check

/-- Linear part of the Euler equation, with the unknown coefficient omitted. -/
def jetSum (m n : ℕ) (F : ℕ → ℕ) (G : ℕ → Sum) (i : ℕ) :=
  foldSums ((List.range i).map fun j =>
    if F (j+1) = 0 then [] else
      times (F (j+1),((m:ℤ)+n)*(j+1)-n*i) (G (i-(j+1))))

def jetRow (m n : ℕ) (F : ℕ → ℕ) (G : ℕ → Sum) (i : ℕ) :=
  add (jetSum m n F G i) (times (1,-(n:ℤ)*i) (G i))

def jetTest (p m n q : ℕ) (F : ℕ → ℕ) (G : ℕ → Sum) :=
  (List.range q).all fun i => modZero p (jetRow m n F G i)

variable {K : Type*} [Field K] {σ : ℕ → K} {p m n q : ℕ} {f g : Polynomial K}
  {F : ℕ → ℕ} {G : ℕ → Sum}

theorem eval_range (σ : ℕ → K) (v : ℕ → Sum) (i : ℕ) :
    eval σ (foldSums ((List.range i).map v)) =
      ∑ j ∈ Finset.range i, eval σ (v j) := by
  have aux (xs ys : List Sum) : eval σ (foldSums (xs++ys)) =
      eval σ (foldSums xs)+eval σ (foldSums ys) := by
    induction xs with
    | nil => simp [foldSums,eval]
    | cons a xs ih => rw [List.cons_append,foldSums,foldSums,eval_add,eval_add,ih,add_assoc]
  induction i with
  | zero => simp [foldSums,eval]
  | succ i ih =>
    rw [List.range_succ,List.map_append,aux,ih,Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,foldSums,eval_add,eval,add_zero]

theorem eval_jetSum (m n : ℕ) (i : ℕ) (hf : ∀ j, value σ (F j) = f.coeff j)
    (hg : ∀ j < i, eval σ (G j) = g.coeff j) :
    eval σ (jetSum m n F G i) = ∑ j ∈ Finset.range i,
      (((m:K)+n)*(j+1)-n*i)*f.coeff (j+1)*g.coeff (i-(j+1)) := by
  rw [jetSum,eval_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hf]
  split
  next h => simp [h,value,eval]
  next =>
    have hj' := Finset.mem_range.mp hj
    rw [eval_times,hg _ (by omega)]
    push_cast
    rfl

theorem eval_jetRow (m n : ℕ) (i : ℕ) (h0 : f.coeff 0 = 1)
    (hf : ∀ j, value σ (F j) = f.coeff j) (hg : ∀ j < i, eval σ (G j) = g.coeff j) :
    eval σ (jetRow m n F G i) = (GD.theta m n f g).coeff i +
      (n:K)*i*(g.coeff i-eval σ (G i)) := by
  rw [jetRow,eval_add,eval_jetSum m n i hf hg,eval_times,value_one,
    GD.theta_recurrence m n g (by rw [← Polynomial.coeff_zero_eq_eval_zero,h0])]
  push_cast
  ring

theorem eval_jet [CharP K p] (h : Good.Segment m n q f g) (hn : 0 < n) (hp : n < p)
    (hq : q ≤ p) (hf : ∀ j, value σ (F j) = f.coeff j) (hg : G 0 = [(1,1)])
    (ht : jetTest p m n q F G = true) (i : ℕ) (hi : i < q) :
    eval σ (G i) = g.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · simp [hz,hg,eval,value_one,h.g0]
    have he := eval_modZero (σ := σ)
      (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
    rw [eval_jetRow m n i h.f0 hf (fun j hj => ih j hj (hj.trans hi)),
      Polynomial.X_pow_dvd_iff.mp h.gap i hi,zero_add] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero
      (Good.natCast_nonzero hn hp) (Good.natCast_nonzero (by omega) (hi.trans_le hq))))).symm

end J2.Check
