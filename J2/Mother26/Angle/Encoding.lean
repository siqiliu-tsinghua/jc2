module

public import J2.Mother26.Angle.Digits

/-! # Checking homogeneous identities in six variables

At a fixed weight up to 28 the linear key below distinguishes the exponent
vectors. Its largest value is 6102. Addition of keys therefore lets us
multiply the packed words directly, without expanding individual products. -/

@[expose] public section
namespace J2.Mother26.Angle

structure Powers where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

namespace Powers

def wt (m : Powers) := m.a + 2*m.b + 3*m.c + 4*m.d + 5*m.e + 6*m.f
def key (m : Powers) := 207*m.b + 5*m.c + 46*m.d + 1179*m.e + m.f
def join (m n : Powers) : Powers :=
  ⟨m.a+n.a,m.b+n.b,m.c+n.c,m.d+n.d,m.e+n.e,m.f+n.f⟩

theorem wt_join (m n : Powers) : (join m n).wt = m.wt + n.wt := by
  unfold wt join
  dsimp
  omega

theorem key_join (m n : Powers) : (join m n).key = m.key + n.key := by
  unfold key join
  dsimp
  omega

set_option maxHeartbeats 3000000 in
private theorem inj_aux {b c d e f B C D E F : ℕ} (h : 2*b+3*c+4*d+5*e+6*f ≤ 28)
  (h' : 2*B+3*C+4*D+5*E+6*F ≤ 28)
  (he : 207*b+5*c+46*d+1179*e+f=207*B+5*C+46*D+1179*E+F) (hle : E ≤ e) :
  b=B ∧ c=C ∧ d=D ∧ e=E ∧ f=F := by
  have hx : E+3 > e := by omega
  have hd : -46 ≤ 5*((c:ℤ)-C)+(f:ℤ)-F ∧ 5*((c:ℤ)-C)+(f:ℤ)-F ≤ 46 := by omega
  have ho : e=E ∨ e=E+1 ∨ e=E+2 := by omega
  rcases ho with h₀|h₀|h₀
  · have hb : b=B ∨ b=B+1 ∨ B=b+1 := by omega
    rcases hb with h₁|h₁|h₁
    · have ha : d=D ∨ d=D+1 ∨ D=d+1 := by omega
      rcases ha with h₂|h₂|h₂ <;> grind
    · have ha : D=d+4 ∨ D=d+5 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : d=D+4 ∨ d=D+5 := by omega
      rcases ha with h₂|h₂ <;> grind
  · have hb : B=b+4 ∨ B=b+5 ∨ B=b+6 ∨ B=b+7 := by omega
    rcases hb with h₁|h₁|h₁|h₁
    · have ha : D=d+7 := by omega
      grind
    · have ha : D=d+4 ∨ D=d+3 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : d=D+1 ∨ d=D+2 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : d=D+5 ∨ d=D+6 := by omega
      rcases ha with h₂|h₂ <;> grind
  · have hb : B=b+10 ∨ B=b+11 ∨ B=b+12 ∨ B=b+13 := by omega
    rcases hb with h₁|h₁|h₁|h₁
    · have ha : D=d+7 ∨ D=d+6 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : D=d+2 ∨ D=d+1 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : d=D+2 ∨ d=D+3 := by omega
      rcases ha with h₂|h₂ <;> grind
    · have ha : d=D+7 := by omega
      grind

theorem eq_of_key {m n : Powers} (hm : m.wt ≤ 28) (h : m.wt = n.wt)
    (hk : m.key = n.key) : m = n := by
  obtain ⟨a,b,c,d,e,f⟩ := m
  obtain ⟨u,v,w,x,y,z⟩ := n
  simp only [wt,key] at hm h hk
  have ha : 2*b+3*c+4*d+5*e+6*f ≤ 28 := by omega
  have hb : 2*v+3*w+4*x+5*y+6*z ≤ 28 := by omega
  rcases le_total y e with hl|hl
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := inj_aux ha hb hk hl
    rw [show a = u by omega]
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := inj_aux hb ha hk.symm hl
  rw [show a = u by omega]

variable {K : Type*} [CommRing K]

def val (m : Powers) (σ : ℕ → K) :=
  σ 1^m.a * σ 2^m.b * σ 3^m.c * σ 4^m.d * σ 5^m.e * σ 6^m.f

theorem val_join (m n : Powers) (σ : ℕ → K) : (join m n).val σ = m.val σ * n.val σ := by
  simp only [val,join,pow_add]
  ring

end Powers

variable {K : Type*} [CommRing K] {σ : ℕ → K}
  {d e : ℕ} {a b : K} {u v : Word}

inductive Encodes (σ : ℕ → K) (d : ℕ) : Word → K → Prop
  | nil : Encodes σ d (0,0) 0
  | push (m : Powers) (i : ℕ) {w : Word} {a : K} (hm : m.wt = d)
      (h : Encodes σ d w a) :
      Encodes σ d (plus (atom m.key i) w) (i*m.val σ+a)

namespace Encodes

theorem single (m : Powers) (i : ℕ) (hm : m.wt = d) :
    Encodes σ d (atom m.key i) (i*m.val σ) := by
  simpa [plus] using push m i hm (.nil (σ := σ))

theorem add (h : Encodes σ d u a) (g : Encodes σ d v b) :
    Encodes σ d (plus u v) (a+b) := by
  induction h with
  | nil => simpa [plus] using g
  | push m i hm _ ih =>
    simpa only [plus,add_assoc] using push m i hm ih

theorem scale (m : Powers) (i : ℕ) (hm : m.wt = d) (h : Encodes σ e u a) :
    Encodes σ (d+e) (times (atom m.key i) u) (i*m.val σ*a) := by
  induction h with
  | nil => simpa [times] using (nil (d := d+e) (σ := σ))
  | push n j hn _ ih =>
    have he := push (m.join n) (i*j) (by rw [Powers.wt_join,hm,hn]) ih
    rw [Powers.val_join,Nat.cast_mul,mul_mul_mul_comm (i:K) (j:K)] at he
    simpa only [times,plus,atom,Nat.shiftLeft_eq,Powers.key_join,mul_add,pow_add,
      mul_mul_mul_comm i j] using he

theorem mul (h : Encodes σ d u a) (g : Encodes σ e v b) :
    Encodes σ (d+e) (times u v) (a*b) := by
  induction h with
  | nil => simpa [times] using (nil (d := d+e) (σ := σ))
  | push m i hm _ ih =>
    simpa only [times,plus,add_mul] using (scale m i hm g).add ih

open Polynomial
private theorem lift_sum (h : Encodes σ d u a) (φ : ℕ → K)
    (hφ : ∀ m : Powers, m.wt = d → φ m.key = m.val σ) :
    ∃ f : Polynomial K, WordFor u X f ∧ f.sum (fun i c => c * φ i) = a := by
  induction h with
  | nil => exact ⟨0,⟨0,eval_zero,eval_zero,eval₂_zero ..⟩,sum_zero_index ..⟩
  | push m i hm _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨_,(for_atom X m.key i).plus hf,?_⟩
    rw [sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),he,
      ← map_natCast C,C_mul_X_pow_eq_monomial,sum_monomial_index _ _ (by simp),hφ m hm]

theorem zero [CharP K 37] (h : Encodes σ d u a) (hw : d ≤ 28)
    (hv : valid 6200 u = true) : a = 0 := by
  classical
  let φ (i : ℕ) := if hi : ∃ m : Powers, m.wt = d ∧ m.key = i then hi.choose.val σ else 0
  have hφ (m : Powers) (hm : m.wt = d) : φ m.key = m.val σ := by
    have hi : ∃ n : Powers, n.wt = d ∧ n.key = m.key := ⟨m,hm,rfl⟩
    dsimp [φ]
    rw [dite_eq_left hi,Powers.eq_of_key (hi.choose_spec.1.trans_le hw)
      (hi.choose_spec.1.trans hm.symm) hi.choose_spec.2]
  obtain ⟨f,hf,he⟩ := h.lift_sum φ hφ
  rw [← he,hf.zero hv,sum_zero_index]

end Encodes
end J2.Mother26.Angle
