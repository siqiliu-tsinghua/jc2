module

public import J2.IntegralAxis.Test.Right

/-! # Soundness of the modular power certificates for root and angular gaps -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

def gap (R : Rule) (D : Table) (i : ℕ) : Form :=
  if R.a = 0 then right D (4*R.k+1+i) else Form.code (D.gaps i)

/-- For a nonzero quadratic coefficient in the affine response, the first
nonzero tail coefficient occurs at k+1. The square of this coefficient is
removed from all gaps to keep the certificates small. -/
def checkGaps (p : ℕ) (R : Rule) (D : Table) (n : ℕ) :=
  if R.a = 0 then true else
  batch p n fun i =>
    9*right D (4*R.k+1+i)-2*Form.power (D.coef (R.k+1)) 2*gap R D i

structure Combo where
  multiples : ℕ → Codes
  extra : ℕ → Codes

def finish (p : ℕ) (R : Rule) (D : Table) (n : ℕ) (L : Combo) (j m : ℕ) :=
  Form.test p (Form.power (D.coef j) m +
    Form.total (fun i => Form.code (L.extra i)*row R D i) (2*R.k) +
    Form.total (fun i => gap R D i*Form.code (L.multiples i)) n)

structure Checked (p : ℕ) (R : Rule) (D : Table) (n : ℕ) : Prop where
  valid : Valid R p
  bound : 4*R.k+n < 7*R.k-1
  root : checkRoot p R D = true
  left : checkLeft p R D = true
  right : checkRight p R D (4*R.k+n) = true
  gaps : checkGaps p R D n = true

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}
variable {R : Rule} {D : Table}
variable [CharP K p]

theorem Assigned.gap (h : Assigned R e c f g φ) (hd : Checked p R D n)
    (hi : i < n) : (gap R D i).eval e = 0 := by
  have v := hd.valid
  have ht := h.right v hd.root hd.left hd.bound hd.right (4*R.k+1+i) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (h.model.dg.trans_lt (by omega))] at ht
  by_cases ha : R.a = 0
  · simpa only [Test.gap,ha,↓reduceIte] using ht
  have hl := hd.gaps
  simp only [checkGaps,ha,↓reduceIte] at hl
  have he := batch_ok e v hl hi
  have hk := v.big
  have hp := v.char
  have hb := R.bounds
  rw [Form.eval_sub,Form.eval_mul,Form.eval_mul,Form.eval_mul,Form.eval_ofNat,
    Form.eval_ofNat,Form.eval_power,ht,h.toInstance.root v hd.root (R.k+1) (by omega),
    mul_zero,zero_sub,neg_eq_zero] at he
  have hn := Good.natCast_nonzero (K := K) (p := p) (by decide : 0 < 2) (by omega)
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hn (pow_ne_zero 2 (h.regular ha)))

theorem Assigned.vanish (h : Assigned R e c f g φ) (hd : Checked p R D n)
    {L : Combo} {m : ℕ} (hj : j ≤ R.depth) (hc : finish p R D n L j m = true) :
    φ.coeff j = 0 := by
  have v := hd.valid
  have he := Form.verified e v.pos v.prime hc
  rw [Form.eval_add,Form.eval_add,Form.eval_total,Form.eval_total,Form.eval_power,
    h.toInstance.root v hd.root j (by omega)] at he
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [Form.eval_mul,h.toInstance.extra v hd.root (Finset.mem_range.mp hi),mul_zero]),
    Finset.sum_eq_zero (fun i hi => by
      rw [Form.eval_mul,h.gap hd (Finset.mem_range.mp hi),zero_mul]),add_zero,add_zero] at he
  exact eq_zero_of_pow_eq_zero he

theorem Checked.regular {s a : ℕ} (hd : Checked p ⟨k,s,a,0⟩ D n)
    (ha : 0 < a) {L : Combo} {m : ℕ}
    (hc : finish p ⟨k,s,a,0⟩ D n L (k+1) m = true) (hr : Regular k (s:K) a) : False := by
  obtain ⟨u,b,c,f,g,φ,h,hφ⟩ := hr
  let R : Rule := ⟨k,s,a,0⟩
  let e : Form.Env K := ⟨b,u,slots R f φ⟩
  have hl : Assigned R e c f g φ := by
    refine ⟨⟨?_,?_⟩,rfl,fun _ => hφ⟩
    · simpa only [eval_num,Form.eval_snd,Rule.slope,e,R,ha.ne',↓reduceIte,Form.eval_fst] using h
    intro i hi
    change slots R f φ i = _
    simp only [slots,hi,↓reduceIte]
  have hk : 3 ≤ k := hd.valid.big
  have hi : k+1 ≤ R.depth := le_trans (by omega : k+1 ≤ 2*k) R.bounds.1
  exact hφ (hl.vanish hd hi hc)

theorem Checked.exceptional {d : ℤ} (hd : Checked p ⟨k,1,0,d⟩ D n)
    {L : Combo} {m : ℕ} (hc : finish p ⟨k,1,0,d⟩ D n L i m = true)
    (hi : i < 2*k) (he : d = ((k:ℤ)-i)*(2*k-i)) (hr : Exceptional K k i) : False := by
  obtain ⟨u,c,f,g,φ,h,hφ⟩ := hr
  let R : Rule := ⟨k,1,0,d⟩
  let e : Form.Env K := ⟨0,u,slots R f φ⟩
  have hl : Assigned R e c f g φ := by
    refine ⟨⟨?_,?_⟩,rfl,fun hn => False.elim (hn rfl)⟩
    · simpa only [eval_num,Form.eval_snd,Rule.slope,e,R,↓reduceIte,Form.eval_int,he,Int.cast_mul,
        Int.cast_natCast,Int.cast_sub,Int.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h
    intro j hj
    change slots R f φ j = _
    simp only [slots,hj,↓reduceIte]
  exact hφ (hl.vanish hd (hi.le.trans R.bounds.1) hc)

end J2.IntegralAxis.Test
