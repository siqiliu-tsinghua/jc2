module

public import J2.Fourteen400.Gap
public import J2.Cluster.Forced
public import J2.Residue.ChildDelay
public import J2.Poles.SingleMoment
public import J2.Poles.NestedSplit
public import J2.CommonRow.Index
public import J2.Residue.Select

/-! # The order-four site on the tenfold cover -/

@[expose] public section
noncomputable section
namespace J2.Fourteen400
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G S T : Plane K} {f g l A B W : K[X]} {u v z J a b : K} {i j k N m n : ℕ}

omit [IsAlgClosed K] in
private theorem fixed {t : ℤ} (h : Chart P Q 3 4 18 27 4) (hp : Grid P 13 10 t)
    (path : Shifts 3 4 27 4 P Q U V) : U = P ∧ V = Q := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ s hz ih =>
    obtain ⟨rfl,rfl⟩ := ih
    have hg := hp.pure s hz h.rp h.kp h.first.mem
    obtain ⟨d,e,u⟩ := h.cut t
    have hh := u.weight
    have := u.dp
    omega


/-- A simple root makes the common index equal to the source index.
The fourfold site therefore cannot split again. The grid also forbids a shift. -/
theorem angle {t : ℤ} (h : Face 3 4 18 27 14 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hw : f.rootMultiplicity z = 1) (hp : Grid P 13 10 t) :
    Tie P Q 3 4 4 11 3 := by
  obtain ⟨i,hi⟩ := CommonRow.index (z := 0) h (by omega) (by omega)
  obtain rfl := hi.last (z := z) (by rw [hw]; decide)
  have g := h.at_zero hz (by decide)
  obtain ⟨U,V,a,b,d,e,path,h',t,u,ht|⟨_,L,sp,hm⟩⟩ := g.resolve
  · have he := u.critical_eq ht h'.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime (by decide : Nat.Coprime 11 3)
      (by norm_num at he; omega)
    obtain ⟨rfl,rfl⟩ := fixed g hp path
    exact t
  have hd := sp.degree t.bp
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (col L)
    (degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h'.kp.ne'))
  have hp' := (rootMultiplicity_pos (sp.col_ne t.bp)).mpr hw
  have hl := lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hm w)
  have path' : Shifts 3 4 27 4 (center 0 P) (center 0 Q) U V := by
    simp only [center,map_zero,add_zero,subst_id]
    exact path
  exact (lt_irrefl _ (hi.split hz path' h' t u sp hp' hl).1).elim

omit [IsAlgClosed K] in
theorem signal (h : Face 3 4 18 27 14 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (t : Tie P Q 3 4 4 11 3) (hv : Value P (y K*Q) 12 256 22 0) : False := by
  have g := h.at_zero hz (by decide)
  obtain ⟨L,he,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at he
  have he' := t.endForm (P := P) (Q := Q) (z := 0) g (by simp [center]; exact .refl)
    h.first h.second (h.centered 0) he (d := 10) rfl (by decide) rfl
  obtain ⟨ht,hl⟩ := (MomentLead.y K 11 3).1.initial_mul t.second
  obtain ⟨R,hd,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first ht rfl (by decide) he'.da
  rw [hl,(MomentLead.y K 11 3).2,pow_one] at hdiv
  exact obstruction he' (by norm_num [h.jn]) hd (hr.trans (zero_mul _)) hdiv

theorem selected (h : Face 3 4 18 27 14 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hs : ∀ a : K, a ≠ 0 → f.rootMultiplicity a ≤ 1)
    (hi : i ≤ 22) (hv : AtIndex P (G*Q) 42 256 i v) :
    Value P (G*Q) 12 256 i v := by
  obtain ⟨B,R,g,rfl⟩ := hv
  have hb := g.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have he := g.select_custom (k := 12) (z := 0) (i := i)
    (by rw [hb,order_pow h.monic.ne_zero,hz]) (by decide) (by decide) (by omega)
  simp only [center,map_zero,add_zero,subst_id] at he
  apply he
  intro a ha hl w hw
  rw [hb,order_pow h.monic.ne_zero] at hl hw
  have h₁ : f.rootMultiplicity a = 1 := by have := hs a ha; omega
  rw [h₁] at hw
  exact (h.chart h₁ (by decide)).delay (by decide +kernel) (by decide : Nat.Coprime 33 2)
    rfl (by omega) (by decide : 33*(3*1)+33*(4*1) ≤ 2*256) G _ hw

end J2.Fourteen400
