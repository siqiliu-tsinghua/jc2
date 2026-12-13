module

public import J2.OneFortyFour.Divide
public import J2.TwoRoots.Short

/-! # The two support bounds coming from an integral split -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Residue OneFortyFour TwoRoots

variable {K : Type*} [Field K] {P Q F G U V H : Plane K} {z a b α β J : K}
  {r s n m i d e k l q : ℕ}

theorem back (h : Shifts r s n k P Q U V)
    {w : Weight} {R S : ℤ} (hw : ∀ i : ℕ, 0 < i → i < n → (i:ℤ)*w 0 ≤ w 1)
    (hp : Bound w U R) (hq : Bound w V S) : Bound w P R ∧ Bound w Q S := by
  induction h with
  | refl => exact ⟨hp,hq⟩
  | @push A B _ i z _ t hi _ _ ih =>
    have hi' := hw i t.ap hi
    have aux (F : Plane K) {E : ℤ} (hf : Bound w (subst (x K) (shiftY i z) F) E) :
        Bound w F E := by
      have := hf.subst (bound_x K w) (bound_shiftY hi' (-z))
      simpa [subst_subst,shiftY,add_assoc] using this
    exact ih (aux A hp) (aux B hq)

theorem steep (h : Bound (inward 1 1) P (-(n:ℤ)))
    (hu : Bound (inward 1 3) (child n P) (-(m:ℤ))) :
    Bound (inward 4 3) P (-(3*(n:ℤ)+m)) := by
  intro v hv
  have hv' := h v hv
  rw [wt_inward] at hv'
  let i := v 0 + v 1 - n
  have he : entry (child n P) i (v 1) = entry P (v 0) (v 1) :=
    h.dir_entry (by decide) (by dsimp [i]; omega)
  have ht := hu (idx i (v 1)) (MvPolynomial.mem_support_iff.mpr (he.trans_ne
    (by rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hv)))
  rw [wt_inward,idx_left,idx_right] at ht
  rw [wt_inward]
  dsimp [i] at ht
  omega

open Polynomial

theorem single {f : Polynomial K} (hf : f ≠ 0) (hd : f.natDegree = k+1)
    (hz : f.rootMultiplicity z = k) :
    ∃ c a : K, c ≠ 0 ∧ a ≠ 0 ∧ f.comp (X+C z) = C c*(X^k*(X-C a)) := by
  let g := f.comp (X+C z)
  have hg : g ≠ 0 := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hf
  have hm := GD.unit_monic hg
  have ho : (GD.unitLeading g).rootMultiplicity 0 = k := by
    rw [GD.unit_order hg,show g = f.comp (X+C z) from rfl,order_comp hf (by simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  obtain ⟨L,he,hn⟩ := order_factor hm.ne_zero 0
  rw [ho,map_zero,sub_zero] at he
  have hL := (monic_X_pow k).of_mul_monic_left (show (X^k*L).Monic from he ▸ hm)
  have hd' : (GD.unitLeading g).natDegree = k+1 := by
    rw [GD.unit_degree hg,show g = f.comp (X+C z) from rfl,natDegree_comp,
      natDegree_X_add_C,mul_one,hd]
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hL.ne_zero,natDegree_X_pow] at hd'
  rw [← coeff_zero_eq_eval_zero] at hn
  have hc := leadingCoeff_ne_zero.mpr hg
  refine ⟨_,_,hc,neg_ne_zero.mpr hn,?_⟩
  rw [map_neg,sub_neg_eq_add,← hL.eq_X_add_C (by omega),← he,GD.unitLeading,
    mul_left_comm,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]

structure Tier (P : Plane K) (n m e : ℕ) (a α : K) : Prop where
  nz : a ≠ 0
  unit : α ≠ 0
  low : Bound (inward 1 1) P (-(n:ℤ))
  edge : border (child n P) = C α*(X^m*(X-C a)^e)
  bottom : Bound (inward 4 3) P (-(3*(n:ℤ)+m))

theorem Tier.shift (h : Tier P n m e a α) (z : K) (hi : 1 < i) :
    Tier (subst (x K) (shiftY i z) P) n m e a α := by
  obtain ⟨hp,he⟩ := child_step h.low hi z
  exact ⟨h.nz,h.unit,hp,he.trans h.edge,
    h.bottom.subst (bound_x _ _) (bound_shiftY (by rw [inward_zero,inward_one]; omega) z)⟩

theorem from_split {f : Polynomial K} {c : K} (ha : a ≠ 0) (hα : α ≠ 0) (hc : c ≠ 0)
    (hp : Bound (inward 1 1) P (-(n:ℤ)))
    (ht : border (child n P) = C α*f^e)
    (he : f.comp (X+C z) = C c*(X^k*(X-C a)))
    (hv : Bound (inward 1 3) (center z (child n P)) (-↑(e*k:ℕ))) :
    Tier (subst (x K) (shiftY 1 z) P) n (e*k) e a (α*c^e) := by
  have hb := hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) z)
  have hh : child n (subst (x K) (shiftY 1 z) P) = center z (child n P) :=
    reindex_shear (by decide) P z _
  refine ⟨ha,mul_ne_zero hα (pow_ne_zero e hc),hb,?_,steep hb (by rw [hh]; exact hv)⟩
  rw [hh,border_center,ht,mul_comp,C_comp,pow_comp,he,mul_pow,mul_pow,← pow_mul,
    mul_comm k e,map_mul,map_pow,mul_assoc]

theorem split_tier [CharZero K] [IsAlgClosed K] (g : Chart P Q 2 3 16 3 12)
    (t : Tie P Q 2 3 12 1 1) (u : Cut 2 3 16 3 12 1 1 4 2)
    (h : Split P Q H 2 3 12 1 1) (hz : (col H).rootMultiplicity z = 11) :
    ∃ a α β, Tier (subst (x K) (shiftY 1 z) P) 24 22 2 a α ∧
      Tier (subst (x K) (shiftY 1 z) Q) 36 33 3 a β := by
  have ht := g.child t u h z hz (by decide)
  obtain ⟨U,V,path,_,hw⟩ := ht.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨hu,hv⟩ := back path (w := inward 1 3)
    (by intro i hi _; rw [inward_zero,inward_one]; omega) hw.first hw.second
  obtain ⟨c,a,hc,ha,he⟩ := single (h.col_ne t.bp) (k := 11) (h.degree t.bp) hz
  obtain ⟨α,β,hα,hβ,hp,hq⟩ := h.powers
  have h₁ : Bound (inward 1 1) P (-↑(24:ℕ)) := t.first
  have h₂ : Bound (inward 1 1) Q (-↑(36:ℕ)) := t.second
  refine ⟨a,_,_,from_split (e := 2) ha hα hc h₁ ?_ he hu,from_split (e := 3) ha hβ hc h₂ ?_ he hv⟩
  · rw [child,h₁.border_reindex]
    change col (front P (2*12) 1 1) = _
    rw [hp,map_mul,col_C,map_pow]
  · rw [child,h₂.border_reindex]
    change col (front Q (3*12) 1 1) = _
    rw [hq,map_mul,col_C,map_pow]

open Opposite

theorem parent (g : Chart P Q 2 3 16 3 12) : Cluster.Parent P 2 16 4 := by
  intro d e hd h
  have h₁ := h 0
  rw [row_order_zero,g.first.ord] at h₁
  have hh := cancel_step (n := 12) (by decide : 0 < 2) h₁
  simpa only [← Nat.mul_sub] using Nat.dvd_sub hd hh

theorem choices : Cluster.live 2 3 16 3 4 0 1 12 =
    [⟨1,1,4,2,11,[1]⟩,⟨1,1,4,2,1,[11]⟩,⟨1,1,4,2,0,[11,1]⟩] :=
  by decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem resolve (g : Chart P Q 2 3 16 3 12) :
    ∃ U V, Shifts 2 3 3 12 P Q U V ∧ Chart U V 2 3 16 3 12 ∧
      ∃ z a α β, Tier (subst (x K) (shiftY 1 z) U) 24 22 2 a α ∧
        Tier (subst (x K) (shiftY 1 z) V) 36 33 3 a β := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  refine ⟨U,V,path,h,?_⟩
  obtain ⟨L,ho,hL⟩ := Cluster.split h (parent h) (grid_one _) (grid_one _) t u hlt s hm
  rw [choices] at hL
  simp only [List.mem_cons,Cluster.Choice.mk.injEq,List.not_mem_nil,or_false] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,h₈⟩|⟨rfl,rfl,rfl,rfl,_,h₈⟩
  · exact ⟨0,split_tier h t u s h₀⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 11 ∈ masses L by simp [h₈])
    exact ⟨x,split_tier h t u s hx⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 11 ∈ masses L by simp [h₈])
    exact ⟨x,split_tier h t u s hx⟩

open Poles MvPolynomial in
theorem input (h : Branch P Q H z 64 2 3 48 16 4 1 16 3 12) :
    ∃ (s : Coords K) (F G : Plane K) (J a α β : K), J ≠ 0 ∧
      F = s.pulled 32 P ∧ G = s.pulled 48 Q ∧ Tier F 24 22 2 a α ∧ Tier G 36 33 3 a β ∧
      Bound (dir 1 1) F 32 ∧ Bound (dir 1 1) G 48 ∧
      jac (rev 32 F) (rev 48 G) = MvPolynomial.C J*x K^1 := by
  obtain ⟨A,B,hm,ht,hp,hq,hdeg⟩ := h.column_input (γ := 5) rfl rfl
  obtain ⟨U,V,path,g,w,a,α,β,hU,hV⟩ := resolve ht
  have hu : Level (dir 1 5) U 32 :=
    (path.bounds (w := dir 1 5) (by intro i _ hi; rw [dir_zero,dir_one]; omega) hp hq).1
  have hv := hu.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) w)
  have hm' := (hm.path path).shift w (by decide : 0 < 1)
  have g' := g.move (by decide : 0 < 1) w
  obtain ⟨J,hJ,hj⟩ := g'.equation
  have h₁ : Upper 32 48 1 3 (subst (x K) (shiftY 1 w) U) (subst (x K) (shiftY 1 w) V)
      (border (subst (x K) (shiftY 1 w) U)) (border (subst (x K) (shiftY 1 w) V)) J := by
    refine ⟨rfl,rfl,g'.first.ne,g'.second.ne,by decide,by decide,?_,?_,by decide,by decide,?_,hJ,hj⟩
    · rw [border_shear _ (by decide : 0 < 1),path.border_eq.1,hdeg]
    · apply not_full_of_order g'.first.ne (z := 0)
      · rw [row_order_zero,g'.first.ord]; decide
      · rw [row_order_zero,g'.first.ord,border_shear _ (by decide : 0 < 1),path.border_eq.1,hdeg]; decide
    · norm_num; intros; omega
  obtain ⟨F,G,⟨⟨p,hn,he,hg⟩,hF,hG⟩,hr,_,_,hh,hi⟩ := h₁.lower_preserving
    (fun X Y => Moved (reindex (mixed 4 1) 32 1 P) (reindex (mixed 4 1) 48 1 Q) X Y ∧ Tier X 24 22 2 a α ∧ Tier Y 36 33 3 a β)
    (fun z hi ⟨h₁,h₂,h₃⟩ => ⟨h₁.shift z (by omega),h₂.shift z hi,h₃.shift z hi⟩)
    ⟨hm',hU,hV⟩ (k := 5) (by decide) hv
    (by intro i hi; rw [inward_zero,inward_one]; omega) hU.low hV.low
  obtain ⟨s,hshift⟩ := Coords.choose p hn
  rw [hshift] at he hg
  exact ⟨s,F,G,J,a,α,β,hr.jn,he,hg,hF,hG,hh,hi,reverse_source hh hi hr.equation (by decide)⟩

end J2.Discriminant
