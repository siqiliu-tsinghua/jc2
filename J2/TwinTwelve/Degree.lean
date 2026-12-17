module

public import Mathlib.Tactic.ComputeDegree
public import J2.Univariate.RootPower

/-! # A square difference at half the nominal degree forces an affine relation -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B D L T W p q u r R V : K[X]} {a b c d e k l s t : K} {m n i : ℕ}
omit [CharZero K] in
theorem gap (ha : A.natDegree = n) (hl : B.natDegree < n) :
    (A+B).natDegree = n :=
  (natDegree_add_eq_left_of_natDegree_lt (hl.trans_eq ha.symm)).trans ha

omit [CharZero K] in
theorem bound_of_mul (ha : A.natDegree = n) (hn : 0 < n)
    (h : (A*B).natDegree ≤ n+m) : B.natDegree ≤ m := by
  by_cases hb : B = 0
  · simp [hb]
  rw [natDegree_mul (ne_zero_of_natDegree_gt (hn.trans_eq ha.symm)) hb,ha] at h
  omega

omit [CharZero K] in
theorem bound_of_pow (ha : A.natDegree = n) (hn : 0 < n)
    (h : (A^i*B).natDegree ≤ i*n+m) : B.natDegree ≤ m := by
  by_cases hi : i = 0
  · simpa [hi] using h
  exact bound_of_mul (by rw [natDegree_pow,ha]) (by positivity : 0 < i*n) h

omit [CharZero K] in
theorem bound_sub (h : (A-B).natDegree ≤ n) (hb : B.natDegree ≤ n) :
    A.natDegree ≤ n := by
  simpa using natDegree_add_le_of_degree_le h hb

theorem binary (ht : T.natDegree = n) (h : (T^2-V^2).natDegree ≤ n) :
    ∃ s t : K, T = C s*V+C t := by
  have hh : (T-V).natDegree ≤ 0 ∨ (T+V).natDegree ≤ 0 := by
    by_contra! he
    rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt he.2)
      (ne_zero_of_natDegree_gt he.1)] at h
    have hz : ((T-V)+(T+V)).natDegree < n :=
      (natDegree_add_le _ _).trans_lt (by omega)
    rw [show (T-V)+(T+V) = C (2:K)*T by rw [map_ofNat]; ring,
      natDegree_C_mul (by norm_num),ht] at hz
    exact lt_irrefl _ hz
  rcases hh with h₁|h₁
  · refine ⟨1,(T-V).coeff 0,?_⟩
    rw [map_one,one_mul,← eq_C_of_natDegree_le_zero h₁]
    ring
  refine ⟨-1,(T+V).coeff 0,?_⟩
  rw [map_neg,map_one,← eq_C_of_natDegree_le_zero h₁]
  ring

def Through (B A : K[X]) : Prop := ∃ f : K[X], A = f.comp B

namespace Through

omit [CharZero K]

theorem base (B : K[X]) : Through B B := ⟨X,by rw [X_comp]⟩
theorem const (B : K[X]) (k : K) : Through B (C k) := ⟨C k,by rw [C_comp]⟩
theorem add (h : Through B A) (g : Through B T) : Through B (A+T) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  exact ⟨f+g,by rw [add_comp]⟩
theorem mul (h : Through B A) (g : Through B T) : Through B (A*T) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  exact ⟨f*g,by rw [mul_comp]⟩
theorem sub (h : Through B A) (g : Through B T) : Through B (A-T) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  exact ⟨f-g,by rw [sub_comp]⟩
theorem pow (h : Through B A) (n : ℕ) : Through B (A^n) := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f^n,by rw [pow_comp]⟩

theorem even (h : Through B A) (hb : B.natDegree = 2) : A.natDegree ≠ 35 := by
  obtain ⟨f,rfl⟩ := h
  rw [natDegree_comp,hb]
  omega

end Through

def trial (p u : K[X]) (a b : K) :=
  u^4-p^5+C a*p*u^3+C b*p^2*u^2

omit [CharZero K] in
theorem trial_near (hp : p.natDegree ≤ 8) (hu : u.natDegree ≤ 10)
    (ht : T.natDegree ≤ 8) (hv : V.natDegree ≤ 10)
    (hr : r.natDegree+i ≤ 8) (hs : R.natDegree+i ≤ 10) (ep : p = T+r)
    (eu : u = V+R) (a b : K) :
    (trial p u a b-trial T V a b).natDegree ≤ 40-i := by
  have he : trial p u a b-trial T V a b =
      R*(u^3+u^2*V+u*V^2+V^3)-r*(p^4+p^3*T+p^2*T^2+p*T^3+T^4)+
      C a*(r*u^3+T*R*(u^2+u*V+V^2))+C b*(r*(p+T)*u^2+T^2*R*(u+V)) := by
    unfold trial
    rw [show r = p-T by rw [ep,add_sub_cancel_left],
      show R = u-V by rw [eu,add_sub_cancel_left]]
    ring
  rw [he]
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_) ?_
  all_goals (compute_degree; omega)

omit [CharZero K] in
theorem trial_shift (hp : p.natDegree = 8) (ht : T.natDegree ≤ 8)
    (hu : u.natDegree = 10) (hr : r.natDegree ≤ 2) (hs : R.natDegree ≤ 4)
    (ep : p = T+r) (eu : u = V+R) (hv : V.natDegree ≤ 10)
    (h : (trial p u a b).natDegree = 35) :
    (trial T V a b).natDegree = 35 := by
  have hd := trial_near (i := 6) hp.le hu.le ht hv (by omega) (by omega) ep eu a b
  simpa using natDegree_sub_eq_left_of_natDegree_lt
    (show (trial p u a b-trial T V a b).natDegree < (trial p u a b).natDegree by omega) |>.trans h

/-- At index 35 the two squares agree strictly above degree four. -/
theorem force_quartic (hp : p.natDegree = 8) (hu : u.natDegree = 10)
    (ht : T.natDegree = 4) (hb : B.natDegree = 2)
    (hr : r.natDegree ≤ 2) (hs : R.natDegree ≤ 6)
    (ep : p = T^2+r) (eu : u = T^2*B+R) (h : (trial p u a b).natDegree = 35) :
    ∃ s t : K, T = C s*(B^2+C (a/2)*B)+C t := by
  have hd := trial_near (i := 4) hp.le hu.le (by rw [natDegree_pow,ht])
    (by compute_degree; omega) (by omega) (by omega) ep eu a b
  have hl : (trial (T^2) (T^2*B) a b).natDegree ≤ 36 := by
    have hl := natDegree_sub_le (trial p u a b) (trial p u a b-trial (T^2) (T^2*B) a b)
    rw [sub_sub_cancel,h] at hl
    omega
  apply binary ht
  apply bound_of_pow (i := 8) ht (by decide)
  have he : T^8*(T^2-(B^2+C (a/2)*B)^2) =
      C (b-(a/2)^2)*T^8*B^2-trial (T^2) (T^2*B) a b := by
    rw [trial,map_sub,map_pow,show C a = 2*C (a/2) by
      rw [← show C (2:K) = 2 by rw [map_ofNat],← map_mul,show 2*(a/2) = a by ring]]
    ring
  rw [he]
  exact (natDegree_sub_le _ _).trans (max_le (by compute_degree; omega) hl)

end J2.TwinTwelve
