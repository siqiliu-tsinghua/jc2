module

public import J2.GD.Jet.Orbit

/-! # Finite logarithmic derivatives and root power sums -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {m n q : ℕ} {f g A B : Polynomial K}

/-- A represents -X f'/f modulo X^q. -/
def Log (q : ℕ) (f A : Polynomial K) : Prop := X^q ∣ radial f+A*f

namespace Log

theorem one : Log q (1:Polynomial K) 0 := by simp [Log,radial]

theorem mul (h : Log q f A) (l : Log q g B) : Log q (f*g) (A+B) := by
  have he : radial (f*g)+(A+B)*(f*g) = (radial f+A*f)*g+(radial g+B*g)*f := by
    rw [radial,radial,radial,derivative_mul]
    ring
  rw [Log,he]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left l _)

theorem pow (h : Log q f A) (d : ℕ) : Log q (f^d) (d*A) := by
  induction d with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using (one (q := q) (K := K))
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) (F G : ι → Polynomial K)
    (h : ∀ i ∈ s, Log q (F i).reverse (G i)) :
    Log q (∏ i ∈ s, F i).reverse (∑ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty,reverse,natDegree_one,reflect_one,pow_zero]
    exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,reverse_mul_of_domain]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem theta_iff (h : Log q f A) (l : Log q g B) (hf : f.eval 0 = 1) (hg : g.eval 0 = 1) :
    X^q ∣ theta m n f g ↔ X^q ∣ (m:Polynomial K)*A-(n:Polynomial K)*B := by
  have hh : X^q ∣ theta m n f g+(f*g)*((m:Polynomial K)*A-(n:Polynomial K)*B) := by
    convert dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h g) (m:Polynomial K))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left l f) (n:Polynomial K)) using 1
    rw [theta]; ring
  rw [← xpow_cancel (g := (m:Polynomial K)*A-(n:Polynomial K)*B) (show (f*g).eval 0 ≠ 0 by rw [eval_mul,hf,hg,one_mul]; exact one_ne_zero)]
  exact ⟨fun hd => by simpa using dvd_sub hh hd,fun hd => by simpa using dvd_sub hh hd⟩

end Log

def pole (q : ℕ) (a : K) : Polynomial K :=
  (C a * X) * ∑ j ∈ Finset.range q, (C a * X)^j

theorem log_pole (a : K) (q : ℕ) : Log q (X-C a).reverse (pole q a) := by
  rw [Log,reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one,
    pole,mul_assoc (C a * X),geom_sum_mul_neg,radial,derivative_sub,derivative_one,
    derivative_mul,derivative_C,derivative_X]
  convert dvd_mul_of_dvd_right (dvd_mul_left (X^q) (C a^q)) (-(C a * X)) using 1
  rw [mul_pow]; ring

theorem pole_zero (a : K) (q : ℕ) : (pole q a).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,pole,eval_mul,eval_mul,eval_X,mul_zero,zero_mul]

theorem pole_coeff (a : K) (hj : m+1 < q) : (pole q a).coeff (m+1) = a^(m+1) := by
  rw [pole,mul_assoc,coeff_C_mul,coeff_X_mul,finsetSum_coeff,Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (by omega))]
  · rw [mul_pow,← map_pow,coeff_C_mul_X_pow,ite_eq_left rfl,pow_succ',mul_comm a]
  intro j _ hj
  rw [mul_pow,← map_pow,coeff_C_mul_X_pow]
  simp [hj.symm]

theorem log_distinct (f : Polynomial K) (q : ℕ) :
    Log q (rad f).reverse (∑ a ∈ f.roots.toFinset, pole q a) :=
  Log.prod _ _ _ (fun a _ => log_pole a q)

theorem log_roots [IsAlgClosed K] (hf : f.Monic) (q : ℕ) :
    Log q f.reverse (∑ a ∈ f.roots.toFinset, (f.rootMultiplicity a:Polynomial K)*pole q a) := by
  have he := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  conv => arg 2; rw [he]
  apply Log.prod
  intro i _
  rw [reverse_pow]
  exact (log_pole i q).pow _

end J2.GD
