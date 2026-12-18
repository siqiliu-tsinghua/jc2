module

public import J2.Eight351.Jet

/-! # Using the two interpolation certificates -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

variable {b : Record} {t y u v s a : K}

/-- The three sample values determine a quadratic. With the first derivatives
they determine a quintic. The two normalizations use different powers of s. -/
structure Chart (t y u v z w s a : K) (j : ℕ) (M R : K[X]) : Prop where
  exact : Parameters t y u v z w s
  nz : z ≠ 0
  nw : w ≠ 0
  ne : z ≠ w
  unit : s ≠ 0
  source : ∃ d ≠ (0:K), clockOp (cubic z w) M R = C d
  size : (a = s*s ∧ M.natDegree < 3 ∧ R.natDegree < 7) ∨
    (a = s^6 ∧ M.natDegree < 6 ∧ R.natDegree < 6)
  front : M.eval z = a*u^3 ∧ R.eval z = a*(j*v*y)
  other : M.eval w = a*y^3 ∧ R.eval w = a*(j*v*u)
  zero : M.eval 0 = a*(j*v*(z-w)) ∧ R.eval 0 = a*(-u*y)

variable [CharP K 19]

theorem Chart.small (g : Chart t y u v z w s a j M R) (h : b.valid j = true)
    (ha : a = s*s) (hm : M.natDegree < 3) (hr : R.natDegree < 7) : False := by
  simp only [Record.valid,Bool.and_eq_true] at h
  subst a
  obtain ⟨d,hd,hc⟩ := g.source
  let σ := assign t R.coeff
  have e := g.exact.exact h.1.1.1 R.coeff
  obtain ⟨p,q,r⟩ := e.sites h.1.1.2
  have he : poly σ 3 b.light = M := by
    apply equal g.nz g.nw g.ne (m := 1) (.inl rfl) (degree (by decide) _) hm _ (by intro h₀; contradiction)
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact p.short.trans g.front.1.symm
    · exact q.short.trans g.other.1.symm
    exact r.short.trans g.zero.1.symm
  have hf : poly σ 7 Form.input = R := recover hr (fun _ hi => input _ _ hi)
  have hv := relation_ok (σ := σ) (u := b.testSmall) (m := 3) (n := 7)
    (A := .word b.z) (B := .word b.w) (p := b.light) (q := Form.input)
    (d := d) (by decide) (by simp [Record.testSmall]) (by rw [hf,he,e.first,e.second]; exact hc)
  have ht := Form.checked σ h.1.2
  rw [Form.eval_sub,hv,zero_sub,neg_eq_zero,Form.eval_mul,Form.eval_mul,e.sign,
    input _ _ (by decide),coeff_zero_eq_eval_zero] at ht
  exact mul_ne_zero (mul_ne_zero g.unit g.unit) (units_at hc hd (by simp : (0:K) ∈ [z,w,0])).2 ht

theorem Chart.large (g : Chart t y u v z w s a j M R) (h : b.valid j = true)
    (ha : a = s^6) (hm : M.natDegree < 6) (hr : R.natDegree < 6) : False := by
  simp only [Record.valid,Bool.and_eq_true] at h
  subst a
  obtain ⟨d,hd,hc⟩ := g.source
  let φ (i : ℕ) := move z w (if i = 0 then z else if i = 1 then w else 0) M
  let σ := assign t φ
  have e := g.exact.exact h.1.1.1 φ
  obtain ⟨p,q,r⟩ := e.sites h.1.1.2
  have eq (x : K) (hx : x ∈ [z,w,0]) :
      Same (poly σ 6 b.left) M x ∧ Same (poly σ 6 b.right) R x := by
    obtain ⟨hv,hu⟩ := simple g.nz g.nw g.ne hx
    have hn := (units_at hc hd hx).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact p.agree hv hu hc hn g.front.1 g.front.2
    · exact q.agree hv hu hc hn g.other.1 g.other.2
    exact r.agree hv hu hc hn g.zero.1 g.zero.2
  have he : poly σ 6 b.left = M :=
    equal g.nz g.nw g.ne (m := 2) (.inr rfl) (degree (by decide) _) hm
      (fun _ hx => (eq _ hx).1.1) (fun _ _ hx => (eq _ hx).1.2)
  have hf : poly σ 6 b.right = R :=
    equal g.nz g.nw g.ne (m := 2) (.inr rfl) (degree (by decide) _) hr
      (fun _ hx => (eq _ hx).2.1) (fun _ _ hx => (eq _ hx).2.2)
  have hv := relation_ok (σ := σ) (u := b.testLarge) (m := 6) (n := 6)
    (A := .word b.z) (B := .word b.w) (p := b.left) (q := b.right)
    (d := d) (by decide) (by simp [Record.testLarge]) (by rw [hf,he,e.first,e.second]; exact hc)
  have ht := Form.checked σ h.2
  rw [Form.eval_sub,hv,zero_sub,neg_eq_zero,e.power] at ht
  exact pow_ne_zero _ g.unit ht

theorem Chart.impossible (g : Chart t y u v z w s a j M R) (h : b.valid j = true) : False := by
  rcases g.size with ⟨ha,hm,hr⟩ | ⟨ha,hm,hr⟩
  · exact g.small h ha hm hr
  exact g.large h ha hm hr

end Cert

end J2.Eight351
