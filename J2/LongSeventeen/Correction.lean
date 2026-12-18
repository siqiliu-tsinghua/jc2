module

public import J2.LongSeventeen.Light
public import J2.LongSeventeen.Moments

/-! # The degree two tests detecting the light-pole correction -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}

/-- Keep the unlocalized residue and the contribution of the marked root
together, so weight changes act on both by the same polynomial. -/
structure Both (P Q G : Plane K) (v w : K) : Prop where
  all : Read P (G*Q) 9 v
  localPart : Value P (G*Q) 34 160 9 w

theorem Both.add {p q : K} (h : Both P Q G v w) (g : Both P Q T p q) :
    Both P Q (G+T) (v+p) (w+q) := by
  constructor <;> rw [add_mul]
  · exact h.all.add g.all
  exact h.localPart.add g.localPart

theorem Both.scale (h : Both P Q G v w) (p : K) :
    Both P Q (MvPolynomial.C p*G) (p*v) (p*w) := by
  constructor <;> rw [mul_assoc]
  · exact h.all.scale p
  simpa using h.localPart.pad p 0

/-- No degree two test with a nonzero linear coefficient can vanish at
every double root of the residual factor. -/
def Constraint (H : Polynomial K) : Prop :=
  ∀ D : K[X], D.natDegree ≤ 2 →
    (∀ t : K, t ≠ 0 → H.rootMultiplicity t = 2 → D.eval t = 0) → D.coeff 1 = 0

variable {f g s : K[X]} {u : K}

theorem at_nine [CharZero K] (p : Site P Q f g s u J)
    (t : ∀ j, Read P (y K^j*Q) 9 (M 9 j)) (h : Marked 24 P Q H J) :
    Both P Q (y K^9) (M 9 9) (u*s.coeff 9) := by
  obtain ⟨w,hw⟩ := local_value h (t 9)
  exact ⟨t 9,(p.diagonal hw (by decide) (by decide) rfl) ▸ hw⟩

theorem at_ten (p : Site P Q f g s u J)
    (t : ∀ j, Read P (y K^j*Q) 9 (M 9 j)) (h : Marked 24 P Q H J) :
    Both P Q (y K^10) (M 9 10) 0 := by
  obtain ⟨w,hw⟩ := local_value h (t 10)
  have he : w = 0 := hw.early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    p.p (n := 61) ((weight_y K _).mul p.q) (by decide) (by decide)
  exact ⟨t 10,he ▸ hw⟩

theorem at_eight [CharZero K] (p : Site P Q f g s u J) (t : ∀ j, Read P (y K^j*Q) 9 (M 9 j))
    (h : Marked 24 P Q H J) (m : Values P Q M) (l : Ninth M) :
    Both P Q (y K^8) (M 9 8) 0 := by
  obtain ⟨w,hw⟩ := local_value h (t 8)
  have e := (p.next hw (by decide) (by decide) (k := 1) rfl).amplitude
    (by decide) (by decide) p.term.da (Or.inl rfl) (by intro; contradiction)
  rw [coeffX_vertical_mul,map_mul,border_vertical] at e
  obtain ⟨α,c,hc⟩ := p.move
  have h₁ := m.next₁ p hc (by decide : 7 ≤ 8) (j := 2) rfl
  norm_num [l.quiet] at h₁
  have he : α = 0 := h₁.resolve_right (m.nonzero p).2
  obtain ⟨v,hv⟩ := local_value h (t 9)
  have hz := hc.read (by rw [p.term.da]; decide) (j := 8)
    (p.edge hv (by decide) (by decide) rfl) e
  have h₀ : w = 0 := by simpa [he] using hz
  exact ⟨t 8,h₀ ▸ hw⟩

variable [CharZero K] [IsAlgClosed K]

theorem constraint_of_row (p : Site P Q f g s u J) (t : ∀ j, Read P (y K^j*Q) 9 (M 9 j))
    (h : Marked 24 P Q H J) (m : Values P Q M) (l : Ninth M) :
    Constraint H := by
  intro D hd hz
  have he := (((at_eight p t h m l).scale (D.coeff 0)).add
    ((at_nine p t h).scale (D.coeff 1))).add ((at_ten p t h).scale (D.coeff 2))
  have ht := select h he.all (by
    intro z hn hr
    have hf : D = C (D.coeff 0)+C (D.coeff 1)*X+C (D.coeff 2)*X^2 := by
      simpa [Finset.sum_range_succ] using D.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    have hv := hz z hn hr
    rw [hf] at hv
    simp only [map_add,map_mul,map_pow,border_y,border_C,
      eval_add,eval_mul,eval_pow,eval_C,eval_X] at hv ⊢
    linear_combination z^8*hv)
  have hc := ht.unique he.localPart (by decide)
  simp only [l.left,l.right,mul_zero,zero_add,add_zero] at hc
  by_contra hx
  have hv := mul_left_cancel₀ hx hc
  have hh := l.middle
  rw [hv,m.diagonal p (by decide : 7 ≤ 8) (j := 3) rfl,
    m.diagonal p (by decide : 8 ≤ 8) (j := 6) rfl] at hh
  apply p.jet.next_hankel
  apply mul_left_cancel₀ (pow_ne_zero 2 p.term.unit)
  linear_combination hh

theorem constraint (p : Site P Q f g s u J) (t : Moments 24 1 P Q M)
    (h : Marked 24 P Q H J) (m : Values P Q M) (l : Ninth M) :
    Constraint H :=
  constraint_of_row p (forward t 9) h m l

theorem Diagonal.constraint (h : Diagonal P Q R H J) :
    Constraint H ∧ ∃ T, Tail H T ∧ T.coeff 1 = 0 := by
  obtain ⟨f,g,s,p⟩ := h.marked.site
  obtain ⟨M,t,v,ht,r⟩ := h.tables
  have l := ninth t v ht r p
  obtain ⟨T,b⟩ := tail h.marked
  have he := row_entry (d := 34) (k := 0) (i := 1) (j := 1+34) p.p rfl
  rw [v.quiet p l.quiet,coeff_zero,zero_row h.marked b 1] at he
  norm_num [convolution,Finset.sum_range_succ] at he
  refine ⟨LongSeventeen.constraint p t h.marked v l,T,b,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
  linear_combination -he

end J2.LongSeventeen
