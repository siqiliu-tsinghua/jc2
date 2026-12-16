module

public import J2.TwoTwentyEight.Noncancel
public import J2.GD.TerminalValue
public import J2.Discriminant.Equations

/-! # Reading the sevenfold coefficient table from compressed polynomials -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial Check Good GD OneSixtyEight.Seven TwoTwentyEight

variable {K : Type*} [Field K] {a b c d e u v w r s t z J : K}
  {f g l A B R : K[X]} {m n p q i j : ℕ} {σ : ℕ → K}

def reads (σ : ℕ → K) (p m : ℕ) (s : K) (f : K[X]) : Prop :=
  2*f.natDegree ≤ m ∧ ∀ i, 2*i ≤ m → value σ (label (p+i)) = s^i*f.coeff i

theorem convolution_sum (hp : reads σ p m s f) (hq : reads σ q n s g)
    (h : 2*i+j = m+n)
    (D : ℕ → ℕ → ℤ) (L : ℕ → ℕ → K)
    (he : ∀ b a, b ≤ i → a ≤ j → 2*b+a = m → (D b a:K) = L b (i-b)) :
    rowValue σ ((List.range (i+1)).flatMap fun b =>
      (List.range (j+1)).flatMap fun a =>
        pairRow (slots p m 1 2 b a) (slots q n 1 2 (i-b) (j-a)) (D b a)) =
      s^i * ∑ b ∈ Finset.range (i+1), L b (i-b)*f.coeff b*g.coeff (i-b) := by
  rw [row_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  rw [row_range]
  have empty (a : ℕ) (ha : a ∈ Finset.range (j+1)) (hn : 2*b+a ≠ m) :
      rowValue σ (pairRow (slots p m 1 2 b a) (slots q n 1 2 (i-b) (j-a)) (D b a)) = 0 := by
    rw [row_pair]
    simp [slots,hn]
  by_cases hm : 2*b ≤ m ∧ 2*(i-b) ≤ n
  · let a := m-2*b
    have ha : a ≤ j := by unfold a; omega
    have hl : 2*b+a = m := by unfold a; omega
    have hr : 2*(i-b)+(j-a) = n := by omega
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)) (fun w hw hn =>
      empty w hw (by omega)),row_pair,he b a hb' ha hl]
    simp only [slots,one_mul,hl,hr,ite_true,Int.cast_one,hp.2 b hm.1,hq.2 (i-b) hm.2]
    conv_rhs => lhs; rw [← Nat.add_sub_of_le hb',pow_add]
    ring
  rw [Finset.sum_eq_zero (fun a ha => empty a ha (by rw [Finset.mem_range] at ha; omega))]
  have hm' := hp.1
  have hn' := hq.1
  rcases not_and_or.mp hm with h|h
  · simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < b by omega)]
  simp [coeff_eq_zero_of_natDegree_lt (show g.natDegree < i-b by omega)]

theorem bracket (hp : reads σ 0 14 s f) (hq : reads σ 16 21 s g) (h : 2*i+j = 35) :
    rowValue σ (localRow 8 12 pt qt i j) = s^i*(theta 3 2 f g).coeff i := by
  unfold localRow pt qt
  rw [convolution_sum hp hq h _ (fun b a => 3*b-2*(a:K)) ?_]
  · congr 1
    rw [theta_coeff,Discriminant.mul_coeff,Discriminant.mul_coeff,Finset.mul_sum,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [GD.radial_coeff,GD.radial_coeff]
    push_cast
    ring
  intro b a hb ha hh
  have he : 2*(i-b)+(j-a) = 21 := by omega
  have ht := congrArg (Nat.cast (R := K)) hh
  have hu := congrArg (Nat.cast (R := K)) he
  push_cast only [Nat.cast_add,Nat.cast_mul] at ht hu
  push_cast
  linear_combination (8-b)*hu-(12-((i-b:ℕ):K))*ht

theorem product (hp : reads σ 0 14 s f) (hl : reads σ 32 14 s l) (h : 2*i+j = 28) :
    rowValue σ (convolution pt zt (-1) i j) = -(s^i*(f*l).coeff i) := by
  unfold convolution pt zt
  rw [convolution_sum hp hl h _ (fun _ _ => -1) (by intros; simp),Discriminant.mul_coeff]
  simp [Finset.sum_neg_distrib]

structure Sheet (σ : ℕ → K) (f g l : K[X]) (s : K) : Prop where
  p : reads σ 0 14 s f
  q : reads σ 16 21 s g
  z : reads σ 32 14 s l

theorem Sheet.frame (h : Sheet σ f g l s) (h₁ : f.coeff 0 = 1) (h₂ : g.coeff 0 = 1)
    (ht : theta 3 2 f g = C J*X^17) (ha : Agree 8 g (f*l)) (hJ : J ≠ 0) (hs : s ≠ 0) :
    Frame σ ∧ value σ 101*value σ 197 = s^17*J := by
  have he := bracket h.p h.q (i := 17) (j := 1) rfl
  rw [ht,coeff_C_mul_X_pow,ite_eq_left rfl,
    show localRow 8 12 pt qt 17 1 = [(101,197,1)] by decide +kernel] at he
  simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Int.cast_one,one_mul] at he
  refine ⟨⟨?_,by simpa [h₁] using h.p.2 0 (by decide),
    by simpa [h₂] using h.q.2 0 (by decide),?_⟩,he⟩
  · intro i j
    unfold system
    split
    · rename_i hu
      rw [bracket h.p h.q hu.1,ht,coeff_C_mul_X_pow,ite_eq_right (by omega),mul_zero]
    split
    · rename_i hu
      have hadd (p q : Row) : rowValue σ (p++q) = rowValue σ p+rowValue σ q :=
        by simp [rowValue]
      rw [hadd,row_pair,product h.p h.z hu.2.2,qt,slots,ite_eq_left (by omega),
        h.q.2 i (by omega),ha.coeff hu.1,value_one]
      simp
    rfl
  exact left_ne_zero_of_mul (he.trans_ne (mul_ne_zero (pow_ne_zero _ hs) hJ))

def assign (f g l : K[X]) (s : K) (i : ℕ) :=
  if i < 16 then s^i*f.coeff i else if i < 32 then s^(i-16)*g.coeff (i-16)
  else s^(i-32)*l.coeff (i-32)

theorem sheet (hf : f.natDegree*2 ≤ 14) (hg : g.natDegree*2 ≤ 21) (hl : l.natDegree < 8)
    (s : K) : Sheet (fun k => assign f g l s (decode k)) f g l s := by
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro i hi
    rw [value_label _ (by omega),assign,ite_eq_left (by omega),zero_add]
  · intro i hi
    rw [value_label _ (by omega),assign,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  intro i hi
  rw [value_label _ (by omega),assign,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

end J2.PureSevens
