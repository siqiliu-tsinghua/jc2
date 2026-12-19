module

public import J2.ThreeEightyFour.TriadNonzero

/-! # One horizontal polynomial suffices for every odd column -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Packet
variable {p q : Place K} {t : Packet K n}

def Aligned (g : K[X]) : {n : ℕ} → Packet K n → Prop
  | _, .start _ => True
  | _, .step t _ _ _ l _ => t.Aligned g ∧ ∃ c : K, l = C c*g

omit [IsAlgClosed K] in
theorem align (h : Chart b u f g p q) (h₀ : t.Fits 0 v) (h₁ : t.Fits b w)
    (hw : w ≠ 0) (he : v*g.eval 0 = w*g.eval b) : t.Aligned g := by
  induction t with
  | start c => trivial
  | @step n t c e r l hl ih =>
    obtain ⟨ha,hh⟩ := h₀
    obtain ⟨hb,ht⟩ := h₁
    have hm : ((2*n+1:ℕ):K) ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
    have hv : v*l.eval 0 = w*l.eval b := by
      apply mul_left_cancel₀ hm
      linear_combination ht - hh
    let a := l.eval 0/g.eval 0
    have hx : a*g.eval 0 = l.eval 0 := div_mul_cancel₀ _ h.eval_L
    refine ⟨ih ha hb,a,linear_unique h.bn hl (natDegree_mul_le.trans (by simpa using
      h.linear)) (by rw [eval_mul,eval_C,hx]) ?_⟩
    rw [eval_mul,eval_C]
    apply mul_left_cancel₀ hw
    linear_combination -hv + a*he - v*hx

theorem aligned (h : Chart b u f g p q) (hs : Rows P b c f) (hp : Pair P Q b)
    (hl : Corner P p) (hr : Corner P q) {T : Packet K 8}
    (ht : along (base b)^8*P = T.expand b u f g) : T.Aligned g := by
  obtain ⟨v,hv⟩ := fits h.left hl ht
  obtain ⟨w,hw⟩ := fits h.right hr ht
  have hn := nonzero h hs hp ht hw
  rw [h.atL] at hv
  rw [h.atR] at hw
  apply align h hv hw hn
  cases T with | step t c₁ e r l hlin =>
  have hc := leading hs ht
  have he := linear h (l := l) (hl := hlin) (t := t) (r := r) (c := c₁) (e := e)
    (by rw [← ht]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  have ha := hv.2
  have hb := hw.2
  rw [he,eval_mul,eval_C] at ha hb
  apply mul_left_cancel₀ (mul_ne_zero hc (by norm_num : ((2*7+1:ℕ):K) ≠ 0))
  linear_combination hb - ha

end Packet

end J2.ThreeEightyFour.Triad
