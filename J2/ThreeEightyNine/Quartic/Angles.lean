module

public import J2.ThreeEightyNine.Quartic.Evaluation
import J2.Poles.Interpolate

/-! # Exclusion of all linear directions on the four reduced roots -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Check.Box Polynomial

variable {K : Type*} [Field K] [CharP K 61] {t : Finset K}

omit [CharP K 61] in
private theorem cubic {a b c d : K} (h : t.card = 4)
    (hw : ∀ r ∈ t, a+r*(b+r*(c+r*d)) = 0) : b = 0 ∧ c = 0 ∧ d = 0 := by
  let q : K[X] := C a+X*(C b+X*(C c+X*C d))
  have he : q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z : ↥t => z.val)
      Subtype.val_injective
    · intro r
      simp only [q,eval_add,eval_mul,eval_X,eval_C]
      exact hw r.val r.property
    rw [Fintype.card_coe,h]
    have aux (x : K) (f : K[X]) : (C x+X*f).natDegree ≤ f.natDegree+1 :=
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega)))
    exact (aux _ _).trans_lt (by
      have h₁ := aux b (C c+X*C d)
      have h₂ := aux c (C d)
      rw [natDegree_C] at h₂
      omega)
  have h₁ := congrArg (fun f : K[X] => f.coeff 1) he
  have h₂ := congrArg (fun f : K[X] => f.coeff 2) he
  have h₃ := congrArg (fun f : K[X] => f.coeff 3) he
  norm_num [q,coeff_add,coeff_X_mul,coeff_C] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

omit [CharP K 61] in
private theorem dependent (e : Env K) (i j k l m n o p : List ℕ)
    {a b : K} (h : t.card = 4)
    (hw : ∀ r ∈ t, Form.eval {e with z := r} (value m n o p) =
      a*Form.eval {e with z := r} (value i j k l)+b) :
    Form.eval e (cross j k n o) = 0 ∧ Form.eval e (cross k l o p) = 0 := by
  let g := fun u => Form.eval e (line u)
  obtain ⟨h₁,h₂,h₃⟩ := cubic (a := g m-a*g i-b) (b := g n-a*g j) (c := g o-a*g k)
    (d := g p-a*g l) h (by
      intro r hr
      have := hw r hr
      rw [value_eval,value_eval] at this
      unfold g
      linear_combination this)
  unfold g at h₁ h₂ h₃
  rw [sub_eq_zero] at h₁ h₂ h₃
  simp only [cross,Form.eval_sub,Form.eval_mul,h₁,h₂,h₃]
  constructor <;> ring

variable {x y z a b : K}

theorem finite (h : Zeroes (⟨x,y,z,0⟩ : Env K) equations)
    (hn : z ≠ 0) (ht : t.card = 4) (hr : ∀ r ∈ t, root x y z r)
    (s : K) (hw : ∀ r ∈ t, (mark x y r*(r+s)^13)^2 = a*(mark x y r*(r+s)^13)+b) :
    False := by
  let e : Env K := ⟨x,s,0,0⟩
  obtain ⟨hu,hv⟩ := dependent e direction0 direction1 direction2 direction3
    doubled0 doubled1 doubled2 doubled3 (a := a) (b := b) ht (by
      intro r h'
      obtain ⟨_,_,_,h₁,h₂⟩ := reduced (s := s) h hn (hr r h')
      exact h₂.trans ((hw r h').trans (by rw [← h₁]; rfl)))
  have he := Form.verified e (by decide : 0 < 61) (by decide) det_ok
  have he' : Form.eval e rel = 0 := by
    obtain ⟨ht,_⟩ := projection h hn
    rw [rel,Form.eval_sub,Form.eval_power,Form.eval_fst,
      series_eval (e := e) (e' := ⟨x,y,z,0⟩) rfl]
    simpa only [rel,Form.eval_sub,Form.eval_power,Form.eval_fst] using ht
  rw [Form.eval_sub,Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_mul,Form.eval_mul,
    det12,det23,hu,hv,he',Form.eval_ofNat e 1] at he
  norm_num at he

theorem constant (h : Zeroes (⟨x,y,z,0⟩ : Env K) equations)
    (hn : z ≠ 0) (ht : t.card = 4) (hr : ∀ r ∈ t, root x y z r)
    (hw : ∀ r ∈ t, (mark x y r)^2 = a*mark x y r+b) : False := by
  let e : Env K := ⟨x,y,z,0⟩
  obtain ⟨hu,_⟩ := dependent e base0 base1 base2 base3
    square0 square1 square2 square3 (a := a) (b := b) ht (by
      intro r h'
      obtain ⟨_,h₁,h₂,_⟩ := reduced (s := y) h hn (hr r h')
      exact h₂.trans ((hw r h').trans (by rw [← h₁]; rfl)))
  have he := Form.verified e (by decide : 0 < 61) (by decide) const_ok
  have he' : Form.eval e rel = 0 := (projection h hn).1
  rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_mul,detConst,hu,he',
    Form.eval_ofNat e 1] at he
  norm_num at he

theorem exclude {u v : K} (h : Zeroes (⟨x,y,z,0⟩ : Env K) equations)
    (hn : z ≠ 0) (ht : t.card = 4) (hr : ∀ r ∈ t, root x y z r)
    (hd : a ≠ 0 ∨ b ≠ 0)
    (hw : ∀ r ∈ t, (mark x y r*(a*r+b)^13)^2 = u*(mark x y r*(a*r+b)^13)+v) :
    False := by
  by_cases ha : a = 0
  · have hb := hd.resolve_left (not_not.mpr ha)
    apply constant (a := u/b^13) (b := v/b^26) h hn ht hr
    intro r h'
    have hh := hw r h'
    rw [ha,zero_mul,zero_add] at hh
    field_simp
    linear_combination hh
  apply finite (a := u/a^13) (b := v/a^26) h hn ht hr (b/a)
  intro r h'
  have hh := hw r h'
  rw [show a*r+b = a*(r+b/a) by field_simp,mul_pow] at hh
  generalize r+b/a = l at *
  field_simp
  linear_combination hh

end J2.ThreeEightyNine.Quartic
