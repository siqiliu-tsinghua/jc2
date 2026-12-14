module

public import J2.ShortNine.Reduction
public import J2.Good.Pair
public import J2.OneFifty.Endgame

/-! # The weighted size bound leaves three one-parameter families -/

@[expose] public section
noncomputable section
namespace J2.ShortNine
open Polynomial

variable {K : Type*} [Field K] {f g l : Polynomial K} {a b : K} {i j k m n p : ℕ}

local notation "L" => Good.linear

inductive Shape : Polynomial K → Prop
  | two (a : K) (ha : a ≠ 0) : Shape (L a^2)
  | one (a b : K) (ha : a ≠ 0) : Shape (L a^1*L b^7)
  | seven (a b : K) (ha : a ≠ 0) : Shape (L a^7*L b^2)

theorem Kind.single (h : Kind i j k) (ha : a ≠ 0) :
    Shape (L a^i) := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  cases h with
  | one => simpa only [hz,one_pow,mul_one] using Shape.one a 0 ha
  | two => exact .two _ ha
  | seven => simpa only [hz,one_pow,mul_one] using Shape.seven a 0 ha
  | eight => simpa only [← pow_add] using Shape.one a a ha
  | nine => simpa only [← pow_add] using Shape.seven a a ha

theorem Kind.pair (h : Kind i j k) (h' : Kind m n p)
    (hi : i+m ≤ 9) (hj : j+n ≤ 22) (hk : k+p ≤ 14)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Shape (L a^i*L b^m) := by
  cases h <;> cases h' <;> try omega
  · exact Shape.one a b ha
  · simpa only [mul_comm] using Shape.seven b a hb
  · simpa only [mul_comm] using Shape.one b a hb
  exact Shape.seven a b ha

theorem Kind.size (h : Kind i j k) : 19 ≤ 2*i+j+k := by cases h <;> decide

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

theorem Special.shape [IsAlgClosed K] (h : Special f g l) : Shape f := by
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
    rw [Good.pair h.f0 ha hb hab (fun t x y => (ht' t x y).1)]
    exact Kind.pair hs ht ((other_order (Good.ne_zero h.f0) rfl hab).trans h.df)
      ((other_order (Good.ne_zero h.g0) rfl hab).trans h.dg)
      ((other_order (Good.ne_zero h.l0) rfl hab).trans h.dl)
      (by simp [ha]) (by simp [hb])
  have hm (t : K) (hat : a ≠ t) := (h.kind t).resolve_right fun ht => hh ⟨t,hat,ht⟩
  rw [Good.single h.f0 ha (fun t x => (hm t x).1)]
  exact Kind.single hs (by simp [ha])

end J2.ShortNine
