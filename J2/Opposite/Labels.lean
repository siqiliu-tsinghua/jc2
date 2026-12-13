module

public import J2.Opposite.Masses
public import J2.Sieve.Edges

/-! # Exhausting the reverse integer labels

The tests use only natural numbers. The nonzero parts are sorted so that
one allocation occurs once, even when several roots have equal order.
The tests deliberately leave general position equations for the next step.
-/

@[expose] public section
namespace J2.Opposite
open Sieve

structure Label where
  p : ℕ
  k : ℕ
  w : ℕ
  e : ℕ
  orders : List ℕ
  deriving DecidableEq, Repr

def partitions (D c : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | fuel+1, cap, n =>
    if n = 0 then [[]] else
      over (min cap n) fun i =>
        if 0 < i ∧ D ∣ c*i then
          (partitions D c fuel i (n-i)).map (i :: ·)
        else []

def atMass (D c B p k w t : ℕ) : List Label :=
  let e := B-p*t
  if 0 < t ∧ D ∣ c*t ∧ D ∣ c*e then
    (partitions D c t t t).map (fun l => ⟨p,k,w,e,l⟩)
  else []

def atWeight (A B D c p w : ℕ) : List Label :=
  let k := (p*A-w)/B
  if 0 < p ∧ p ≤ w ∧ p < k ∧ p.Coprime k ∧ w+k*B = p*A then
    over (B/p) (atMass D c B p k w)
  else []

def before (A B D c : ℕ) : List Label :=
  over B fun p => (List.range (A-B)).flatMap (atWeight A B D c p)

def Label.integer (l : Label) : Bool :=
  let m := l.k-l.p
  let b := m*l.e
  (l.orders.any fun i => decide (l.w ∣ m*i)) ||
    decide (l.w ∣ b ∧ l.p ∣ b/l.w+1)

def Label.count (l : Label) : Bool :=
  let m := l.k-l.p
  decide (GD.fractional m l.w l.e + l.p*(l.orders.map (GD.fractional m l.w)).sum ≤
    m*l.e/l.w + l.p*(l.orders.map (fun i => m*i/l.w)).sum+1)

def Label.test (l : Label) := l.integer && l.count

def labels (A B D c : ℕ) := (before A B D c).filter Label.test

variable {D c cap n fuel p k w A B e : ℕ} {l : List ℕ}

theorem mem_partitions (hs : l.Pairwise (· ≥ ·)) (hn : l.sum = n)
    (h : ∀ i ∈ l, 0 < i ∧ D ∣ c*i) (hc : ∀ i ∈ l, i ≤ cap) (hl : l.length ≤ fuel) :
    l ∈ partitions D c fuel cap n := by
  induction fuel generalizing cap n l with
  | zero =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [he] at hn
    simp [partitions,he,← hn]
  | succ d ih =>
    cases l with
    | nil => simp at hn; simp [partitions,← hn]
    | cons i l =>
      have hh := h i (by simp)
      rw [List.pairwise_cons] at hs
      simp only [List.sum_cons] at hn
      rw [partitions,ite_eq_right (by omega)]
      refine mem_over (i := i) (le_min (hc i (by simp)) (by omega)) ?_
      rw [ite_eq_left hh]
      exact List.mem_map.mpr ⟨l,ih hs.2 (by omega)
        (fun a ha => h a (by simp [ha])) hs.1 (by simpa using hl),rfl⟩

theorem mem_before (hp : 0 < p) (hs : p < k) (hc : p.Coprime k)
    (hl : p ≤ w) (hu : w+B < A) (hw : (w:ℤ) = (p:ℤ)*A-k*B)
    (ht : 0 < l.sum) (hm : B = e+p*l.sum) (hz : D ∣ c*e)
    (hd : D ∣ c*l.sum) (ho : ∀ i ∈ l, 0 < i ∧ D ∣ c*i) (hsort : l.Pairwise (· ≥ ·)) :
    (⟨p,k,w,e,l⟩ : Label) ∈ before A B D c := by
  have h₁ := Nat.le_mul_of_pos_right p ht
  have hb : 0 < B := by omega
  have he : w+k*B = p*A := by exact_mod_cast eq_sub_iff_add_eq.mp hw
  have hk : (p*A-w)/B = k := by rw [← he,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hb]
  have hcap := fun i => List.single_le_sum (l := l) (fun i _ => Nat.zero_le i) i
  have hlen := List.length_le_sum_of_one_le l (fun i hi => (ho i hi).1)
  refine mem_over (i := p) (by omega) (List.mem_flatMap.mpr
    ⟨w,List.mem_range.mpr (by omega),?_⟩)
  simp only [atWeight,hk]
  rw [ite_eq_left ⟨hp,hl,hs,hc,he⟩]
  refine mem_over (n := B/p) (i := l.sum) ((Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)) ?_
  simp only [atMass,show B-p*l.sum = e by omega]
  rw [ite_eq_left ⟨ht,hd,hz⟩]
  exact List.mem_map.mpr ⟨l,mem_partitions hsort rfl ho hcap hlen,rfl⟩

end J2.Opposite
