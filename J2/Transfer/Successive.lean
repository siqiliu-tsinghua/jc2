module

public import J2.Transfer.Turn

/-! # Matching all rows along a sequence of adjacent faces -/

@[expose] public section
noncomputable section
namespace J2.Arc
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {τ : ℤ} {v : Arc K τ}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {p f g j : Polynomial K}

variable [CharZero K]

private theorem Route.finish {u : ℤ} {H : Polynomial K} (h : Route P E r v A f)
    (hq : Top v.outer Q t) (hE : 0 < E) (hc : 0 < c)
    (hl : L ≤ E+B)
    (hj : Along P E r (localJac E F P Q) (E+F-c) (L-c) τ)
    (hH : Layer v.a v.b (t-v.s*F) (v.chart t Q) u H)
    (hw : τ ≤ c) (hle : B*A ≤ E*u) (hdg : E*H.natDegree ≤ B*f.natDegree) :
    E*u = B*A ∧ RowRel A u f H := by
  obtain ⟨hp,ho,hp',ha,hd⟩ := h.rows
  obtain ⟨d,hb,hb'⟩ := (hj h).gap hp hq hE ha hc hl hle (hw.trans (le_mul_of_one_le_left hc.le v.sp))
  have hh : RowRel A u f H := by
    have hx := hp'.bracket hH
    unfold inner at hb
    rw [hb.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at hx
    exact hx
  refine ⟨le_antisymm ?_ hle,hh⟩
  apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hd)
  have he := hh.degrees ha (hp'.ne v.bp) (hH.ne v.bp) hd
  linear_combination A*hdg - E*he

theorem Route.match_rows {u : ℤ} {H : Polynomial K} (h : Route P E r v A f)
    (hq : Top v.outer Q t) (hE : 0 < E) (hc : 0 < c)
    (hr : RowRel (r-v.s*E) (t-v.s*F) (faceCol v.outer r P) (faceCol v.outer t Q))
    (ht : E*(t-v.s*F) = B*(r-v.s*E)) (hl : L ≤ E+B)
    (hj : Along P E r (localJac E F P Q) (E+F-c) (L-c) τ)
    (hH : Layer v.a v.b (t-v.s*F) (v.chart t Q) u H) (hw : τ ≤ c) :
    E*u = B*A ∧ RowRel A u f H := by
  induction h generalizing u H with
  | @first v A f h =>
    have hs := v.starts hq
    let k := (faceCol v.outer t Q).rootMultiplicity v.z
    have hd : 0 < (faceCol v.outer r P).natDegree :=
      h.degPos.trans_le (h.degEq.le.trans (order_le_degree _ _))
    have hu : E*k = B*f.natDegree := by
      have he := hr.orders (sub_pos.mpr h.outerPos) (h.outerTop.faceCol_ne v.sp.ne')
        (hq.faceCol_ne v.sp.ne') hd v.z
      apply mul_left_cancel₀ (sub_pos.mpr h.outerPos).ne'
      rw [h.degEq]
      unfold k
      linear_combination E*he + ((faceCol v.outer r P).rootMultiplicity v.z:ℤ)*ht
    obtain ⟨h₁,h₂⟩ := layer_bounds hs hH
    refine (Route.first h).finish hq hE hc hl hj hH hw ?_ ((mul_le_mul_of_nonneg_left h₂ hE.le).trans_eq hu)
    rw [h.height]
    change v.b*(t-v.s*F)-v.a*k ≤ u at h₁
    linear_combination E*h₁ - v.b*ht + v.a*hu
  | @step v w A D f g h hs hy ht' k hd hg he ha ih =>
    have hq' : Top v.outer Q t := by rwa [outer,← hs]
    have hr' : RowRel (r-v.s*E) (t-v.s*F) (faceCol v.outer r P) (faceCol v.outer t Q) := by
      rwa [outer,← hs]
    obtain ⟨i,I,hi⟩ := layer_exists v.a v.b (t-v.s*F) (v.starts hq').nonzero
    have hj' : E*(t-v.s*F) = B*(r-v.s*E) := by rwa [← hs]
    have hH' : Layer w.a w.b (t-v.s*F) (v.chart t Q) u H := by
      simpa only [chart,outer,hs,hy] using hH
    obtain ⟨h₁,h₂⟩ := hi.turn hH' v.bp w.bp ht'
    obtain ⟨_,_,hm,hn,hm'⟩ := h.rows
    have hu : E*i = B*A ∧ RowRel A i f I := by
      exact ih hq' hr' hj' hi
    have hv : E*I.rootMultiplicity 0 = B*g.natDegree := by
      rw [he]
      apply mul_left_cancel₀ hn.ne'
      have hb := hu.2.orders hn (hm.ne v.bp) (hi.ne v.bp) hm' 0
      linear_combination E*hb + (f.rootMultiplicity 0:ℤ)*hu.1
    refine (Route.step h hs hy ht' k hd hg he ha).finish hq hE hc hl hj hH hw ?_
      ((mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h₂) hE.le).trans_eq hv)
    apply le_of_mul_le_mul_left _ v.bp
    linear_combination E*h₁ + B*ha - w.b*hu.1 + (v.b*w.a-v.a*w.b)*hv

variable [IsAlgClosed K]

theorem Route.follows (hv : Route P E r v A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hs : Along P E r (localJac E F P Q) (E+F-c) (L-c) τ)
    (hτ : 0 < τ) (hw : τ ≤ c) :
    v.Estimate E A Q F B ∧ ∀ x : K, E ∣ B*(p.rootMultiplicity x:ℤ) := by
  obtain ⟨hp,ho,hp',ha,hd⟩ := hv.rows
  have hq := h.guide k l hr hj
  obtain ⟨t,ht⟩ := top_exists v.outer k.top.nonzero
  have hy : 0 < v.outer 1 := hτ
  have he := hq hy ho hp ht
  have hl := l.top.le (h.first.jac_bound k)
  obtain ⟨i,hi,hi'⟩ := h.gap hj l.top.nonzero (by omega) hy ho hp ht he
  obtain ⟨u,H,hH⟩ := layer_exists v.a v.b (t-v.s*F) (v.starts ht).nonzero
  obtain ⟨hu,hrel⟩ := hv.match_rows ht h.pos h.defect (hp.localRel ht hi hi') he
    (by omega) hs hH hw
  refine ⟨⟨t,_,ht,hH.top.bound,?_⟩,fun x => ?_⟩
  · rw [sub_add_cancel,hu]
  refine ⟨H.rootMultiplicity x,?_⟩
  have hor := hrel.orders ha (hp'.ne v.bp) (hH.ne v.bp) hd x
  apply mul_left_cancel₀ ha.ne'
  linear_combination -E*hor - (p.rootMultiplicity x:ℤ)*hu

theorem Route.transfer (hv : Route P E r v A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hs : Along P E r (localJac E F P Q) (E+F-c) (L-c) τ)
    (hτ : 0 < τ) (hw : τ ≤ c)
    (x : K) (hz : E ∣ (L-c)*(p.rootMultiplicity x:ℤ)) :
    E ∣ c*(p.rootMultiplicity x:ℤ) := by
  induction hn : (E+B-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hq := h.guide k l hr hj
    have hq' : Along P E r Q F B τ := fun _ _ _ h' => (h'.follows h k l hr hj hs hτ hw).1
    have hd := (hv.follows h k l hr hj hs hτ hw).2 x
    have hl := l.top.le (h.first.jac_bound k)
    rcases (show L ≤ E+B by omega).eq_or_lt with heq|hlt
    · have hr' := dvd_add (dvd_mul_right E (p.rootMultiplicity x:ℤ)) hd
      rw [← add_mul,← heq] at hr'
      rw [sub_mul] at hz
      exact (dvd_sub_right hr').mp hz
    · rw [← sub_zero L] at hr
      obtain ⟨V,T,B',L',g',j',k',l',hr',hdrop,u,d,ht',hL,he'⟩ :=
        local_improve h.first k l (by decide) h.pos h.up hr (by omega)
      rw [sub_zero] at hr'
      refine ih (E+B'-L').toNat (by omega) k' l' hr' ?_ ?_ ?_ rfl
      · intro w M D hw hw' hP hD
        rw [he'] at hD
        have hd' : d ≠ 0 := fun hz => hD.nonzero (by simp [hz])
        obtain ⟨a,ha⟩ := top_exists w k.top.nonzero
        obtain ⟨b,hb⟩ := top_exists w l.top.nonzero
        have hx : Top w (J2.x K) (w 0) :=
          top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
        have hdv := hD.unique ((hx.pow (T-((u:ℤ)+1)*F).toNat).mul
          (((ha.pow u).mul hb).C_mul hd'))
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht')] at hdv
        rw [hdv,hL]
        linear_combination (u:ℤ)*hq hw hw' hP ha + hj hw hw' hP hb
      · have hd' : d ≠ 0 := fun hz => l'.top.nonzero (by rw [he']; simp [hz])
        intro w M p' hw
        have hh := ((((hq' hw).pow u).mul (hs hw)).scale hd').pad (F' := E+T-c) (by linarith)
        rwa [show E+T-c-(u*F+(E+F-c)) = T-((u:ℤ)+1)*F by ring,
          ← he',← add_sub_assoc,← hL] at hh
      · rw [hL,add_sub_assoc,add_mul,mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right hd _) hz

theorem Route.orders_at (hv : Route P E r v A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (hτ : 0 < τ) (hw : τ ≤ c) (x : K) :
    E ∣ c*(p.rootMultiplicity x:ℤ) := by
  have l : Layer 0 1 (E+F) (localJac E F P Q) c (Polynomial.C z) := by
    rw [he]
    have ht := (layer_border (P := C z) (f := Polynomial.C z) (by simp)
      (Polynomial.C_ne_zero.mpr hz) c).pad (L := E+F) (by omega)
    rw [← hn,Int.toNat_natCast,mul_comm] at ht
    exact ht
  have hj : Guides P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro w a b _ _ _ hq
    rw [he] at hq
    have hx : Top w (J2.x K) (w 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow n).C_mul hz),hn]
    ring
  refine hv.transfer h k l (by rw [sub_self]; exact rowRel_C _ _ _) hj ?_ hτ hw x (by simp)
  rw [he,sub_self,← hn]
  intro w _ _ _
  exact (Estimate.unit n w).scale hz

theorem Route.orders {v : Arc K} (hv : Route P E r v A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (x : K) :
    E ∣ c*(p.rootMultiplicity x:ℤ) :=
  hv.orders_at h k hz hn he (by decide) h.defect x

end J2.Arc
