module

public import J2.Fourteen400.Gap
public import J2.Cluster.Forced
public import J2.Residue.ChildDelay
public import J2.Poles.SingleMoment
public import J2.Poles.NestedSplit
public import J2.Residue.Select

/-! # An isolated fourfold terminal site on the eightfold cover -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

private theorem angle {t u : ℤ} (h : Face 3 4 4 19 12 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hp : Grid P 13 8 t) (hq : Grid Q 13 8 u) :
    Tie P Q 3 4 4 1 3 := by
  have g := h.at_zero hz (by decide)
  obtain ⟨_,_,path,_,tie⟩ := g.forced_grid g.parent_index hp hq (by decide +kernel)
    (by decide : Nat.Coprime 1 3) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path tie (by decide)
  exact tie

omit [IsAlgClosed K] in
private theorem signal (h : Face 3 4 4 19 12 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (t : Tie P Q 3 4 4 1 3) (hv : Value P (y K*Q) 12 256 2 0) : False := by
  have g := h.at_zero hz (by decide)
  obtain ⟨L,he,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at he
  have he' := t.endForm (P := P) (Q := Q) (z := 0) g (by simp [center]; exact .refl)
    h.first h.second (h.centered 0) he (d := 8) rfl (by decide) rfl
  obtain ⟨ht,hl⟩ := (MomentLead.y K 1 3).1.initial_mul t.second
  obtain ⟨R,hd,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first ht rfl (by decide) he'.da
  rw [hl,(MomentLead.y K 1 3).2,pow_one] at hdiv
  exact Fourteen400.obstruction he' (by norm_num [h.jn]) hd (hr.trans (zero_mul _)) hdiv

private theorem selected (h : Face 3 4 4 19 12 P Q f J) (hz : f.rootMultiplicity 0 = 4)
    (hs : ∀ a : K, a ≠ 0 → f.rootMultiplicity a ≤ 1)
    (hi : i ≤ 2) (hv : AtIndex P (G*Q) 36 256 i v) :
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
  exact (h.chart h₁ (by decide)).delay (by decide +kernel) (by decide : Nat.Coprime 3 2)
    rfl (by omega) (by decide : 3*(3*1)+3*(4*1) ≤ 2*256) G _ hw

theorem eight_signal {t u : ℤ} (h : Face 3 4 4 19 12 P Q f J)
    (ho : Orbits f l 8 4) (hl : Opposite.masses l = [1])
    (hp : Grid P 13 8 t) (hq : Grid Q 13 8 u) (hv : AtIndex P (y K*Q) 36 256 2 0) : False := by
  apply signal h ho.order_zero (angle h ho.order_zero hp hq)
  apply selected h ho.order_zero _ le_rfl hv
  intro x hx
  rw [ho.order hx]
  by_contra! hy
  have hh := (Opposite.masses_mem l).mpr ⟨x^8,(root_mem ho.ne).mpr (by omega),rfl⟩
  rw [hl,List.mem_singleton] at hh
  omega

end J2.Twelve400
