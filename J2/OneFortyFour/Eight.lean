module

public import J2.Double.Boundary
public import J2.Eightfold.End

/-! # The contribution of the eightfold pole for an arbitrary leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.OneFortyFour

open Double Residue Polynomial NinetyNine.Eight
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R S T L B V H : Plane K} {J z : K} {f W G : Polynomial K} {F : Family K} {e : ℕ}

theorem eight (hc : Chart P Q 2 3 3 2 8) :
    Tie P Q 2 3 8 1 3 ∧ Cut 2 3 3 2 8 1 3 1 5 := by
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.critical_eq he hc.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 1 3) (by omega)
    have hw := u.weight
    have hs := u.source
    rw [show d = 1 by omega,show e = 5 by omega] at u
    exact ⟨t,u⟩
  obtain ⟨H,hH⟩ := hc.split t u he
  obtain ⟨z,l,v,_,hw⟩ := hc.descend t u he hH (NinetyNine.no_pure hc (by decide) t u hH)
  exact absurd (v.accept (hw.survives v.smaller.le)) (by decide +kernel)


theorem strong (hc : Chart P Q 2 3 3 2 8)
    (heq : localJac 6 9 P Q = MvPolynomial.C J*x K^13) (hj : J ≠ 0)
    (hp : Piece P Q B V 16 30) (hb : border B = Polynomial.X^16) :
    entry V 3 15 ≠ 0 := by
  intro hv
  have t := (eight hc).1
  have hw := hp.zoom (by decide) hb (by decide : 0 < 1) (by decide : 0 < 3) t.first
    (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hw
  have he := inward_source t.first t.second heq
  have hd := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.first (by simpa using t.first)
  have hd' := NinetyNine.degree_at_slope (by decide : 0 < 3) hc.second (by simpa using t.second)
  norm_num at hw he hd hd'
  rw [← map_mul MvPolynomial.C] at he
  exact NinetyNine.terminal_nonzero hw hd hd' he (mul_ne_zero (by norm_num) hj) hv


theorem third (g : Principal 3 2 12 8 6 P Q f W J) : W.coeff 3 ≠ 0 := by
  obtain ⟨B,R,hr,hb,hw⟩ := g.poly.jet g.pos (by decide : 0 < 30)
  intro hz
  obtain ⟨_,_,hp,hb,hv⟩ := g.toColumn.focus hr hb (by decide) (by decide) (by decide)
    (by decide : 3 < 2*3) (by decide) ((hw 3 (by decide)).trans hz)
    (by intro j hj hj'; interval_cases j <;> decide +kernel)
  exact strong (g.chart (by decide)) g.equation g.jn hp hb hv

theorem family (g : Column 3 2 12 8 P Q f J) :
    ∃ F : Family K, F.Simple ∧ F.poly.natDegree = 4 ∧ F.step = 11 ∧ f = X^8*F.poly := by
  obtain ⟨M,he,hn⟩ := order_factor g.monic.ne_zero 0
  rw [g.root,map_zero,sub_zero] at he
  have hm := g.monic
  rw [he] at hm
  have hm' := (monic_X_pow 8).of_mul_monic_left hm
  have hd := g.deg
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hm'.ne_zero,natDegree_X_pow] at hd
  refine ⟨⟨M,11,hn⟩,?_,show M.natDegree = 4 by omega,rfl,he⟩
  intro z hz
  have hz' : z ≠ 0 := fun h₀ => hn (h₀ ▸ hz)
  have ho : f.rootMultiplicity z = M.rootMultiplicity z := by
    rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hm'.ne_zero),
      rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero 8 hz'),zero_add]
  have h₁ := order_le_degree M z
  have h₂ := (rootMultiplicity_pos hm'.ne_zero).mpr hz
  have h₃ : M.rootMultiplicity z = 1 := by
    by_contra h'
    have ht := (g.other ho (by omega)).survives le_rfl
    have hle : M.rootMultiplicity z ≤ 4 := by omega
    have hge : 2 ≤ M.rootMultiplicity z := by omega
    interval_cases M.rootMultiplicity z <;> revert ht <;> decide +kernel
  obtain ⟨B,hB,hb⟩ := order_factor hm'.ne_zero z
  rw [h₃,pow_one] at hB
  change (derivative M).eval z ≠ 0
  rw [hB,derivative_mul,derivative_X_sub_C]
  simpa using hb

omit [CharZero K] [IsAlgClosed K] in
theorem wide_block (hd : F.poly.natDegree = 4) (hs : F.step = 11)
    (hp : Bound (axis 0) P (↑(3*e:ℕ))) (hq : Bound (axis 1) P (↑(12*e:ℕ)))
    (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (X^8*F.poly)^e) : Block (revX (3*e) P) e F := by
  apply block hp hl ht
  intro i j hj hi
  rw [hd,hs]
  rcases hi with rfl|hi
  · omega
  have hh := hq _ hi
  rw [wt_axis,idx_right] at hh
  omega

theorem no_table (h : Small S T L F J G) (hF : F.Simple) (hd : F.poly.natDegree = 4)
    (hs : F.step = 11) (hj : J ≠ 0) : False := by
  obtain ⟨W,V,A,p,d,hw,_,hA,hp,he,hV,hb⟩ := h.relation hF (by omega) (by omega) hj
  exact Eightfold.aux_impossible hd (show V.natDegree = 3 by omega) he hj fun _ _ hr h₀ =>
    Eightfold.shape hd hw (by omega) hA hp hr h₀

theorem narrow (g : Principal 3 2 12 8 6 P Q f W J) (hp : Bound (axis 0) P 6) :
    Bound (axis 0) Q 9 := by
  have hn := pow_ne_zero 2 g.monic.ne_zero
  have hd : (f^2).natDegree = 24 := by rw [natDegree_pow,g.deg]
  have ht : (f^2).rootMultiplicity 0 = 16 := by rw [order_pow g.monic.ne_zero,g.root]
  have h : Tall P 6 2 (f^2) :=
    ⟨by decide,by decide,layer_border g.first hn _,
      not_full_of_order hn (show 0 < (f^2).rootMultiplicity 0 by omega) (by omega),
      by rw [hd]; decide⟩
  have gg := h.outer (layer_border g.second (pow_ne_zero _ g.monic.ne_zero) 9)
    g.jn (by decide : (↑(13:ℕ):ℤ) = 6+9-2) g.equation
  exact gg.1.right (by decide) (by decide) g.origin g.pos hp g.poly.height

theorem exclude33 (h : Branch P Q H z 48 2 3 33 12 3 1 3 2 8)
    (w : Normal P Q 2 3 36 12) : False := by
  obtain ⟨U,V,f,W,J,g,hp⟩ := principal h w rfl (by have := h.col_zero; omega)
    (n := 6) rfl (by decide)
  have hh := third g
  have hn : W ≠ 0 := fun hz => hh (by rw [hz,coeff_zero])
  have hd := g.degree (by decide) (by decide) hp
  have hd' := le_antisymm hd (le_natDegree_of_ne_zero hh)
  obtain ⟨P',Q',g',h₁⟩ := g.lower hn hd' (l := 4) hp
  have h₂ := narrow g' h₁
  obtain ⟨F,hF,hd,hs,hf⟩ := family g'.toColumn
  have t := (eight (g'.chart (by decide))).1
  have hu := wide_block (e := 2) hd hs h₁ g'.poly.height t.first (g'.first.trans (by rw [hf]))
  have hv := wide_block (e := 3) hd hs h₂ g'.secondHeight t.second (g'.second.trans (by rw [hf]))
  have hj := revX_jac (show localJac 6 9 P' Q' = MvPolynomial.C J*x K^13 from g'.equation) h₁ h₂
  obtain ⟨_,_,ha,hb⟩ := scaled_pair hu hv hj
  obtain ⟨_,_,_,_,hc⟩ := NinetyNine.Eight.small ha hb hj
  exact no_table hc hF hd hs g'.jn

end J2.OneFortyFour
