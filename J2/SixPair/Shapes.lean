module

public import J2.SixPair.Reduction
public import J2.Good.Pair
public import J2.OneFifty.Endgame

/-! # The two remaining centred shapes in characteristic 29 -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {a b : K} {i j k m n p : ℕ}
local notation "L" => Good.linear

inductive Shape : Polynomial K → Polynomial K → Polynomial K → Prop
  | equal (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
      Shape (L a^10*L b^2) (L a^15*L b^3) (L a*L b^6)
  | split (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
      Shape (L a^11*L b) (L a^2*L b^16) (L a^4*L b^3)

theorem Kind.size (h : Kind i j k) : 29 ≤ i+j+5*k := by
  unfold Kind at h
  omega

theorem Kind.pair (h : Kind i j k) (h' : Kind m n p)
    (hi : i+m ≤ 12) (hj : j+n ≤ 18) (hk : k+p ≤ 7)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Shape (L a^i*L b^m) (L a^j*L b^n) (L a^k*L b^p) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    try omega
  · simpa only [pow_one,mul_comm] using Shape.split b a hb ha hab.symm
  · simpa only [pow_one,mul_comm] using Shape.equal b a hb ha hab.symm
  · simpa only [pow_one] using Shape.equal a b ha hb hab
  · simpa only [pow_one] using Shape.split a b ha hb hab

theorem linear_first (a : K) (i : ℕ) : (L a^i).coeff 1 = i*a := by
  have ht := coeff_derivative (L a^i) 0
  rw [derivative_pow,coeff_zero_eq_eval_zero] at ht
  simpa [Good.linear,derivative_mul] using ht.symm

variable [CharP K 29]

theorem Special.third (h : Special f g l)
    (ha : Kind (f.rootMultiplicity a) (g.rootMultiplicity a) (l.rootMultiplicity a))
    (hb : Kind (f.rootMultiplicity b) (g.rootMultiplicity b) (l.rootMultiplicity b))
    (hab : a ≠ b) (t : K) (hat : a ≠ t) (hbt : b ≠ t) :
    f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 ∧ l.rootMultiplicity t = 0 := by
  apply (h.kind t).resolve_right
  intro ht
  have := ha.size
  have := hb.size
  have := ht.size
  have := (three_orders (Good.ne_zero h.f0) hab hat hbt).trans h.df
  have := (three_orders (Good.ne_zero h.g0) hab hat hbt).trans h.dg
  have := (three_orders (Good.ne_zero h.l0) hab hat hbt).trans h.dl
  omega

theorem Special.shape [IsAlgClosed K] (h : Special f g l) (hz : f.coeff 1 = 0) : Shape f g l := by
  let S := fun a => Kind (f.rootMultiplicity a) (g.rootMultiplicity a) (l.rootMultiplicity a)
  have hx : ∃ a : K, a ≠ 0 ∧ S a := by
    rcases h.active with hf|hg|hl
    · obtain ⟨a,ha,he⟩ := Good.get_root h.f0 hf
      exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.1⟩
    · obtain ⟨a,ha,he⟩ := Good.get_root h.g0 hg
      exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.2.1⟩
    obtain ⟨a,ha,he⟩ := Good.get_root h.l0 hl
    exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.2.2⟩
  obtain ⟨a,ha,hs⟩ := hx
  by_cases hh : ∃ b, a ≠ b ∧ S b
  · obtain ⟨b,hab,ht⟩ := hh
    have hb : b ≠ 0 := by
      intro he
      subst b
      have hw := Kind.size ht
      rw [rootMultiplicity_eq_zero (x := 0) (p := f) (by simp [IsRoot,← coeff_zero_eq_eval_zero,h.f0]),
        rootMultiplicity_eq_zero (x := 0) (p := g) (by simp [IsRoot,← coeff_zero_eq_eval_zero,h.g0]),
        rootMultiplicity_eq_zero (x := 0) (p := l) (by simp [IsRoot,← coeff_zero_eq_eval_zero,h.l0])] at hw
      omega
    have ht' := h.third hs ht hab
    rw [Good.pair h.f0 ha hb hab (fun t x y => (ht' t x y).1),
      Good.pair h.g0 ha hb hab (fun t x y => (ht' t x y).2.1),
      Good.pair h.l0 ha hb hab (fun t x y => (ht' t x y).2.2)]
    exact Kind.pair hs ht ((other_order (Good.ne_zero h.f0) rfl hab).trans h.df)
      ((other_order (Good.ne_zero h.g0) rfl hab).trans h.dg)
      ((other_order (Good.ne_zero h.l0) rfl hab).trans h.dl)
      (by simp [ha]) (by simp [hb]) (by simpa using hab)
  have hm (t : K) (hat : a ≠ t) := (h.kind t).resolve_right fun ht => hh ⟨t,hat,ht⟩
  have hv := Good.single h.f0 ha (fun t x => (hm t x).1)
  have hd := (order_le_degree f a).trans h.df
  change Kind _ _ _ at hs
  have hi : 0 < f.rootMultiplicity a := by unfold Kind at hs; omega
  exact absurd ((congrArg (fun q : K[X] => q.coeff 1) hv).symm.trans hz) (by
    rw [linear_first]
    exact mul_ne_zero (Good.natCast_nonzero (p := 29) hi (by omega)) (by simp [ha]))

end J2.SixPair
