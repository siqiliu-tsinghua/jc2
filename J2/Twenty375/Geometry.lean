module

public import J2.Twenty375.Signal
public import J2.Twenty375.Slices
public import J2.Twenty375.Pull
public import J2.CoupledNines.Points
public import J2.Poles.Rescale
public import J2.OneFortyFour.Moments

/-! # The marked quadratic and the two remaining light sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


open scoped Classical
variable {w₁ w₂ m₁ m₂ v₁ v₂ p₁ p₂ : K}

structure Pattern (f : K[X]) (a b u v : K) : Prop where
  ab : a ≠ b
  uv : u ≠ v
  left : f.rootMultiplicity a = 9
  right : f.rootMultiplicity b = 9
  first : f.rootMultiplicity u = 1
  second : f.rootMultiplicity v = 1
  pair : mark f = (X-C a)*(X-C b)
  factor : f = mark f^9*((X-C u)*(X-C v))

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem Next.positions (g : Next P Q f J) (h : (mark f).natDegree = 2) :
    ∃ a b u v : K, Pattern f a b u v := by
  rw [mark,nodes_degree] at h
  obtain ⟨a,b,hne,he⟩ := Finset.card_eq_two.mp h
  have ha : f.rootMultiplicity a = 9 := (mem_group (by decide)).mp (by simp [he])
  have hb : f.rootMultiplicity b = 9 := (mem_group (by decide)).mp (by simp [he])
  have ht : mark f = (X-C a)*(X-C b) := by simp [mark,he,nodes,hne]
  obtain ⟨L,hL,hf,ho⟩ := group_factor g.monic (by decide : 0 < 9)
  have hd := g.degree
  rw [hf,((nodes_monic _).pow 9).natDegree_mul hL,natDegree_pow,nodes_degree,he,
    Finset.card_insert_of_notMem (by simp [hne]),Finset.card_singleton] at hd
  obtain ⟨u,v,hl⟩ := OneFortyFour.quadratic hL (by omega)
  have hu (t : K) (hx : t = u ∨ t = v) : f.rootMultiplicity t = 1 ∧ L.rootMultiplicity t = 1 := by
    have hr : L.IsRoot t := by rcases hx with rfl|rfl <;> simp [hl]
    have h₁ := (rootMultiplicity_pos hL.ne_zero).mpr hr
    rw [ho] at h₁ ⊢
    have hh := g.orders t
    split at h₁ <;> split <;> omega
  have hs : u ≠ v := by
    intro hh
    subst v
    have h₂ := (hu u (.inl rfl)).2
    rw [hl,← sq,order_pow (X_sub_C_ne_zero _)] at h₂
    omega
  rw [hl] at hf
  exact ⟨a,b,u,v,hne,hs,ha,hb,(hu u (.inl rfl)).1,(hu v (.inr rfl)).1,ht,hf⟩

omit [IsAlgClosed K] [CharZero K] in
theorem Pattern.sep (h : Pattern f a b u v) :
    a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
  have ha := h.left
  have hb := h.right
  have hu := h.first
  have hv := h.second
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> omega

omit [IsAlgClosed K] [CharZero K] in
theorem Pattern.normalize (h : Pattern f a b u v) (g : Next P Q f J) :
    ∃ F S : K[X], F.Monic ∧ F.natDegree = 20 ∧ Clock 3 5 F S 1 ∧
      CoupledNines.Orders F 1 ((u-b)/(a-b)) ((v-b)/(a-b)) 9 1 := by
  have hn := sub_ne_zero.mpr h.ab
  obtain ⟨ha,hb,hc,hd⟩ := h.sep
  obtain ⟨S,hs⟩ := g.clock
  let F := f.comp (X+C b)
  have hf : F.Monic := g.monic.comp (monic_X_add_C _) (by simp)
  have hF : F.natDegree = 20 := by rw [natDegree_comp,natDegree_X_add_C,mul_one,g.degree]
  have ht (t : K) : (scaled (a-b) 20 F).rootMultiplicity t =
      f.rootMultiplicity ((a-b)*t+b) := by
    rw [scaled_order_at hn hf.ne_zero]
    unfold F
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  refine ⟨_,_,scaled_monic hn hF hf,scaled_degree hn hF,scaled_clock hn (hs.translate_one b) 20,
    ⟨one_ne_zero,div_ne_zero (sub_ne_zero.mpr hc.symm) hn,div_ne_zero (sub_ne_zero.mpr hd.symm) hn,
      ?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro e
    exact ha (by linear_combination (eq_div_iff hn).mp e)
  · intro e
    exact hb (by linear_combination (eq_div_iff hn).mp e)
  · intro e
    exact h.uv (by linear_combination (div_left_inj' hn).mp e)
  · rw [ht,mul_zero,zero_add,h.right]
  · rw [ht,mul_one,sub_add_cancel,h.left]
  · rw [ht,mul_div_cancel₀ _ hn,sub_add_cancel,h.first]
  rw [ht,mul_div_cancel₀ _ hn,sub_add_cancel,h.second]

theorem Lift.ratio (h : Lift P Q R f) (g : Next P Q f J)
    (s : Pattern f a b u v) (hd : (coeffX R 6).natDegree = 2) :
    let ρ := fun t : K => (a-t)/(b-t)
    let r := (coeffX R 6).eval a/(coeffX R 6).eval b
    r = ρ u * ρ v ∨ r = (ρ u)^2 ∨ r = (ρ v)^2 := by
  let T := coeffX R 6
  have hn : T ≠ 0 := ne_zero_of_natDegree_gt (by change 0 < (coeffX R 6).natDegree; omega)
  obtain ⟨p,q,hT⟩ := OneFortyFour.quadratic (GD.unit_monic hn) ((GD.unit_degree hn).trans hd)
  have ht : T = C T.leadingCoeff*((X-C p)*(X-C q)) := by
    rw [← hT,GD.unitLeading,mul_left_comm,← map_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hn),map_one,mul_one]
  have hw (w : K) (he : T.eval w = 0) : w = u ∨ w = v := by
    have hf : f.eval w = 0 := by
      by_contra hv
      exact h.regular g hv he
    have hs : f.rootMultiplicity w ≠ 9 := by
      intro hv
      exact (h.signal g hv).2.1 (by change T.eval w / _ = 0; rw [he,zero_div])
    rw [s.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at hf
    have hm : (mark f).eval w ≠ 0 := nodes_eval (by
      rw [mem_group (by decide : 0 < 9)]; exact hs)
    simpa [hm,sub_eq_zero] using hf
  have hp := hw p (by rw [ht]; simp)
  have hq := hw q (by rw [ht]; simp)
  dsimp only
  change T.eval a/T.eval b = _ ∨ T.eval a/T.eval b = _ ∨ T.eval a/T.eval b = _
  rw [ht]
  simp only [eval_mul,eval_C,eval_sub,eval_X,mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hn),
    ← div_mul_div_comm]
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp [sq,mul_comm]

end J2.Twenty375
