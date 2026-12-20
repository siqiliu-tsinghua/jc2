module

public import J2.Fourteen392.Panel

/-! # 两点的局部坐标与留数平移 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

def partner (a : K) := X+C (2*a-1)
def headAt (A : K[X]) (a : K) := partner a^4*A.comp (X+C a)
def turnAt (A S : K[X]) (a : K) := partner a^2*A.comp (X+C a)*S.comp (X+C a)

structure Window (U : Plane K) (A S : K[X]) (J c a : K) : Prop where
  unit : A.eval a ≠ 0
  rows : ∃ E G, Panel E G U J (c*A.eval a^10) (headAt A a) ∧
    ∀ n, entry E n 1 = (swing (headAt A a) (turnAt A S a)).coeff n

omit [CharZero K] [IsAlgClosed K] in
theorem pair_comp (ha : a = 0 ∨ a = 1) :
    (pair (1:K)).comp (X+C a) = X*partner a := by
  rcases ha with rfl|rfl <;> norm_num [pair,partner,mul_comp,sub_comp,map_ofNat] <;> ring

omit [CharZero K] [IsAlgClosed K] in
theorem headAt_zero (A : K[X]) (ha : a = 0 ∨ a = 1) : (headAt A a).eval 0 = A.eval a := by
  rcases ha with rfl|rfl <;> norm_num [headAt,partner,eval_comp]

omit [CharZero K] [IsAlgClosed K] in
theorem value_mix {r : ℕ → K} {d : ℕ → K}
    (h : ∀ j ≤ i, Value P (y K^j*Q) 12 160 3 (r j)) (hn : n ≤ i+1) :
    Value P (∑ j ∈ Finset.range n, MvPolynomial.C (d j)*(y K^j*Q)) 12 160 3
      (∑ j ∈ Finset.range n, d j*r j) := by
  induction n with
  | zero => simpa using (h 0 (by omega)).pad 0 0
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (ih (by omega)).add (by simpa using (h n (by omega)).pad (d n) 0)

omit [CharZero K] [IsAlgClosed K] in
theorem shift_moment {v : ℕ → K → K} (hv : Trace P Q f v)
    (hf : f ≠ 0) (hz : f.rootMultiplicity a = 4)
    (h : ∀ j ≤ 4, Value (center a P) (y K^j*center a Q) 12 160 3 (entry U (4-j) 3))
    (hi : i ≤ 4) : v i a =
      ∑ j ∈ Finset.range (i+1), (a^(i-j)*(i.choose j:K))*entry U (4-j) 3 := by
  have hx := hv.value _ hi a ((rootMultiplicity_pos hf).mp (by omega))
  rw [hz,map_mul,map_pow,show center a (y K) = _ from subst_y (x K) (y K+MvPolynomial.C a)] at hx
  apply hx.unique _ (by decide)
  have he : (y K+MvPolynomial.C a)^i*center a Q =
      ∑ j ∈ Finset.range (i+1), MvPolynomial.C (a^(i-j)*(i.choose j:K))*
        (y K^j*center a Q) := by
    rw [add_pow,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_pow,map_natCast]; ring
  rw [he]
  exact value_mix (i := i) (fun j hj => h _ (by omega)) le_rfl

theorem Normal.window (h : Normal P Q f J u c)
    {v : ℕ → K → K} (hv : Trace P Q f v)
    (hp : coeffX P 1 = 3*f*(f*derivative N-3*derivative f*N))
    (hn : N = pair 1^2 * sites u id * S) (ha : a = 0 ∨ a = 1) :
    ∃ U, Window U (sites u id) S J c a ∧ ∀ i ≤ 4, v i a =
      ∑ j ∈ Finset.range (i+1), (a^(i-j)*(i.choose j:K))*entry U (4-j) 3 := by
  have hm := h.move a
  have hz : f.rootMultiplicity a = 4 := by
    rcases ha with rfl|rfl
    · exact h.atZero
    exact h.atOther
  have hz' : (f.comp (X+C a)).rootMultiplicity 0 = 4 := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  have hf : f.comp (X+C a) = X^4*headAt (sites u id) a := by
    rw [h.factor,mul_comp,pow_comp,pair_comp ha,mul_pow,mul_assoc,headAt]
  have hd : x K^4 ∣ center a Q^3-center a P^4 := by
    simpa only [map_pow,map_sub,center,subst_x] using map_dvd (center a) h.gap
  have hc : coeffX (center a Q^3-center a P^4) 4 = C c*(f.comp (X+C a))^10 := by
    rw [← map_pow,← map_pow,← map_sub,coeffX_center,h.fourth,mul_comp,C_comp,pow_comp]
  obtain ⟨w,hw⟩ := hm.trace
  obtain ⟨U,hU,he⟩ := hm.panel hz' hf hd hc hw
  rw [headAt_zero _ ha] at hU
  refine ⟨U,⟨h.unit (by rcases ha with rfl|rfl; exact h.nz; exact h.na),_,_,hU,?_⟩,
    fun i hi => shift_moment hv h.monic.ne_zero hz ?_ hi⟩
  · have hs := hm.chart hz' (by decide)
    simp only [center,map_zero,add_zero,subst_id] at hs
    apply column (l := 9) (TwoHundred.central_tie hs).first _ rfl
    apply swing_at hp hf
    rw [hn,mul_comp,mul_comp,pow_comp,pair_comp ha,mul_pow,turnAt]
    ring
  intro j hj
  rw [he j hj]
  have hx := hw.value j hj 0 ((rootMultiplicity_pos hm.monic.ne_zero).mp (by omega))
  simpa only [hz',center,map_zero,add_zero,subst_id] using hx

end J2.Fourteen392
