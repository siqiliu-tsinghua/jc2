module

public import J2.TwoTwenty.Reduction
public import J2.Good.Pair
public import J2.OneFifty.Endgame

/-! # At most two distinct roots and five shapes after reduction -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {f g l : Polynomial K} {a b : K} {i j k m n p : ℕ}

local notation "L" => Good.linear

inductive Shape : Polynomial K → Polynomial K → Polynomial K → Prop
  | small (a : K) (ha : a ≠ 0) : Shape (L a^3) (L a^4) (L a^12)
  | large (a b : K) (ha : a ≠ 0) :
      Shape (L a^9*L b^3) (L a^12*L b^4) (L a^5*L b^12)
  | ten (a b : K) (ha : a ≠ 0) :
      Shape (L a^10*L b^3) (L a^3*L b^4) (L a^9*L b^12)
  | two (a b : K) (ha : a ≠ 0) :
      Shape (L a^2*L b^3) (L a^13*L b^4) (L a^8*L b^12)
  | mixed (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
      Shape (L a^10*L b^2) (L a^3*L b^13) (L a^9*L b^8)

theorem Kind.single (h : Kind i j k) (ha : a ≠ 0) :
    Shape (L a^i) (L a^j) (L a^k) := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  cases h with
  | three => exact .small _ ha
  | nine => simpa only [hz,one_pow,mul_one] using Shape.large a 0 ha
  | twelve => simpa only [← pow_add] using Shape.large a a ha
  | ten => simpa only [hz,one_pow,mul_one] using Shape.ten a 0 ha
  | thirteen => simpa only [← pow_add] using Shape.ten a a ha
  | two => simpa only [hz,one_pow,mul_one] using Shape.two a 0 ha
  | five => simpa only [← pow_add] using Shape.two a a ha

theorem Kind.pair (h : Kind i j k) (h' : Kind m n p)
    (hi : i+m ≤ 13) (hj : j+n ≤ 18) (hk : k+p ≤ 23)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Shape (L a^i*L b^m) (L a^j*L b^n) (L a^k*L b^p) := by
  cases h <;> cases h' <;> try omega
  · simpa only [mul_comm] using Shape.large b a hb
  · simpa only [mul_comm] using Shape.ten b a hb
  · simpa only [mul_comm] using Shape.two b a hb
  · exact Shape.large a b ha
  · exact Shape.ten a b ha
  · exact Shape.mixed a b ha hb hab
  · exact Shape.two a b ha
  · simpa only [mul_comm] using Shape.mixed b a hb ha hab.symm

theorem Kind.size (h : Kind i j k) : 19 ≤ i+j+k := by cases h <;> decide

variable [CharP K 31]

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

theorem Special.shape [IsAlgClosed K] (h : Special f g l) : Shape f g l := by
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
  rw [Good.single h.f0 ha (fun t x => (hm t x).1),
    Good.single h.g0 ha (fun t x => (hm t x).2.1),
    Good.single h.l0 ha (fun t x => (hm t x).2.2)]
  exact Kind.single hs (by simp [ha])

end J2.TwoTwenty
