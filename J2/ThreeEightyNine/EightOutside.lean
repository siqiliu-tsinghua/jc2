module

public import J2.ThreeEightyNine.EightLight
public import J2.Octuple.Propagation

/-! # Leading minors at the first outer face -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Octuple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J z : K} {f : K[X]} {p n q k l i : ℕ} {T : ℕ → Plane K}

def Rows (P Q : Plane K) (T : ℕ → Plane K) : Prop :=
  ∀ j, Residue.Table P (y K^j*Q) (T j) 66 (j+99) 4

def Lead (T : ℕ → Plane K) (q : ℕ) : Prop :=
  (principal (forward T 66) q).det.coeff (q*3) ≠ 0

omit [CharZero K] [IsAlgClosed K] in
theorem Split.tilt (s : Split P p n) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T q) (hq : 1 ≤ q) (hq' : q ≤ 4) :
    let U := reindex (dir p 1) 66 1 P
    let E := 66-6*p
    ∃ (i F : ℕ) (c : ℤ) (V : Plane K) (M : ℕ → K[X]),
      Minors.Table U V U 66 100000 3 M ∧ Moment.Ratio U V E F c ∧ c*66 ≤ E ∧
      i+(q+2*3+2)*E < 100000 ∧ (principal M q).det.coeff i ≠ 0 ∧ q*E+i ≤ q*F+q*q := by
  have hp := s.pos
  have hp' := s.limit
  have ht : Residue.Table P Q R 66 99 4 := h.table
  let a := p*4-1
  have ha : a+1 = p*4 := by unfold a; omega
  obtain ⟨i,M,t,hi,hM⟩ := outside ht hT (k := 136) (by decide) (a := 1) s.level ha hp
    (d := 3) (I := (Fin.val : Fin q → ℕ)) (J := Fin.val)
    (fun r => by omega) (fun s => by omega) (i := q*3) (j := q*(129+4*q))
    (by interval_cases q <;> simp [Fin.sum_univ_succ]) hd 100000
  have hsrc : Source (invert 4 66 P) (invert 4 99 Q) 258 387 2 :=
    ht.source h.source (by decide) (by decide) (by decide)
  obtain ⟨hh,hw⟩ := Residue.tilt ht.first s.level ha
  have hx := hsrc.change (by decide) (by omega : a*66 ≤ p*258) hh
  rw [hw,show p*258-a*66 = 66-6*p by omega] at hx
  norm_num at t hx
  refine ⟨i,_,_,_,M,t,MomentOrder.ratio_of_source hx,by omega,?_,hM,?_⟩
  all_goals interval_cases q <;> norm_num [Fin.sum_univ_succ] at hi ⊢ <;> omega

theorem Split.single (s : Split P p n) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T q) (hq : 1 ≤ q) (hq' : q ≤ 2) : n = 1 := by
  by_contra hn
  obtain ⟨i,F,c,V,M,t,hs,hc,hi,ha,ht⟩ := s.tilt h hT hd hq (by omega)
  have hp := s.pos
  have hpos := s.count
  have hmul : p < p*n := by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < n) hp
  have hsmall : p*n ≤ 10 := by
    rcases s.cases with h'|⟨rfl,h'⟩|⟨h',rfl⟩ <;> omega
  let k := 66-6*(p*n)
  have hdeg : 66 = k+6*(p*n) := by omega
  have hU : Bound (dir p 1) P 66 := s.level
  have hord : (border (reindex (dir p 1) 66 1 P)).rootMultiplicity 0 = k := by
    rw [hU.border_reindex]
    exact Nat.eq_sub_of_add_eq s.order
  rw [hdeg] at t
  have := t.large_site (by omega) (by omega) hq hq' hs (by rwa [← hdeg]) hi
    (I := (Fin.val : Fin q → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
    ha ht hord (fun x hx => by rw [hU.border_reindex]; exact s.light h hn hx)
  omega

private theorem keep {r : ℕ} {M : ℕ → K[X]} {c : ℤ}
    (t : Minors.Table P Q P (k+l) 100000 3 M) (hk : 0 < k) (hl : 0 < l)
    (hs : Moment.Ratio P Q k r c) (hc : c*↑(k+l:ℕ) ≤ k)
    (hq : 0 < q) (hq' : q ≤ 4)
    (hi : i+(q+2*3+2)*k < 100000) (ha : (principal M q).det.coeff i ≠ 0)
    (ht : q*k+i ≤ q*r+q*q) (hz : (border P).rootMultiplicity 0 = k)
    (hn : 2*q ≤ n) (hw : ∀ z, z ≠ 0 → n*(border P).rootMultiplicity z ≤ k) :
    Shares P k q := by
  obtain ⟨h,j,R,S,D,A,hq',td,hd,hN,hr,hs',ha',he⟩ :=
    t.concentrate hk hl hs hc hi (I := (Fin.val : Fin q → ℕ)) (J := Fin.val)
      (fun r => by omega) (fun s => by omega) ha ht hz (n := n) (by omega) hw
  have eq : h = q := by omega
  subst h
  intro a b h₁ h₂ hb x
  exact td.allocation_at hk hd hs (less_count hc (by omega)) hN hr hs' ha' he h₁
    (by omega) (Nat.mul_lt_mul_of_pos_right h₂ hk) hb x

theorem Split.shares (s : Split P p 1) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T q) (hq : 1 ≤ q) (hq' : q ≤ 4) (hpq : 2*q+p ≤ 11) :
    Shares (reindex (dir p 1) 66 1 P) (66-6*p) q := by
  obtain ⟨i,F,c,V,M,t,hs,hc,hi,ha,ht⟩ := s.tilt h hT hd hq hq'
  have hp := s.pos
  have hp' := s.limit
  have hU : Bound (dir p 1) P 66 := s.level
  have hdeg : 66 = 66-6*p+6*p := by omega
  rw [hdeg] at t
  refine keep t (by omega) (by omega) hs (by rwa [← hdeg]) hq hq' hi ha ht ?_
    (n := 11-p) (by omega) ?_
  · rw [hU.border_reindex]
    have ho := s.order
    rw [mul_one] at ho
    exact Nat.eq_sub_of_add_eq ho
  · intro x hx
    rw [hU.border_reindex]
    exact (Nat.mul_le_mul_left _ (s.cap h hx)).trans (by omega)

end J2.ThreeEightyNine.Eights
