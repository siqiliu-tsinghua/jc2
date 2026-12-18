module

public import J2.GD.Terminal
public import J2.Poles.Face
public import J2.Poles.Five
public import J2.OneForty.Positions
public import J2.Residue.Select
public import J2.Residue.Polynomial

/-! # The fourteenfold terminal and its third residue -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

/-- Univariate input at the direct fourteenfold terminal. -/
structure Angle (f g : Polynomial K) (J : K) : Prop where
  first : f.coeff 0 = 1
  second : g.coeff 0 = 1
  fd : f.natDegree ≤ 11
  gd : g.natDegree ≤ 14
  nz : J ≠ 0
  law : GD.theta 5 4 f g = C J * X^25

def Third (K : Type*) [Field K] : Prop :=
  ∀ ⦃f g : Polynomial K⦄ ⦃J : K⦄, Angle f g J →
    ∀ ⦃w : Polynomial K⦄, GD.Jet 1 4 4 f w → w.coeff 3 ≠ 0

structure Marked (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 4 5 3 2 15 P Q f J where
  root : f.rootMultiplicity 0 = 14

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Marked P Q f J where
  hp : Bound (axis 1) P 60
  hq : Bound (axis 1) Q 75

namespace Marked
variable (h : Marked P Q f J)
include h

theorem shape : ∃ β : K, β ≠ 0 ∧ f = X^14*(X-C β) := by
  obtain ⟨p,hp,hp'⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hp
  have hm := (monic_X_pow 14).of_mul_monic_left (show (_*p).Monic by rw [← hp]; exact h.monic)
  have hd := h.degree
  rw [hp,(monic_X_pow _).natDegree_mul hm,natDegree_X_pow] at hd
  refine ⟨-p.coeff 0,neg_ne_zero.mpr (by rwa [coeff_zero_eq_eval_zero]),?_⟩
  rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega),← hp]

variable [CharZero K] [IsAlgClosed K]

theorem end_form :
    Tie P Q 4 5 14 1 5 ∧
    ∃ u f₀ g₀, GD.Terminal 4 5 14 5 25 (initialCol P 1 5 56) (initialCol Q 1 5 70)
      f₀ g₀ u (5*J) := by
  obtain ⟨β,hβ,hf⟩ := h.shape
  have ch := h.chart h.root (by decide)
  obtain ⟨U,V,path,h',ht⟩ := ch.forced (a := 1) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  have hh := ht.endForm h' path h.first h.second (h.centered 0) (g := X-C β)
    (by simpa using hf) (d := 1) rfl (by decide) rfl
  simp only [center,map_zero,add_zero,subst_id] at ht hh
  norm_num at hh
  exact ⟨ht,_,hh.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide) rfl⟩

theorem signal (ht : Third K) (hR : Piece P Q B R 60 128)
    (hb : border B = border P) : entry R 3 59 ≠ 0 := by
  obtain ⟨t,u,f₀,g₀,fm⟩ := h.end_form
  have hp : (border B).rootMultiplicity 0 = 56 := by
    rw [hb,h.first,order_pow h.monic.ne_zero,h.root]
  have hv := hR.select_zero hp (by decide) (by decide)
    (i := 3) (by decide) h.source (by
      intro a hn _
      have ha := other_order h.monic.ne_zero h.root hn
      rw [h.degree] at ha
      rw [hb,h.first,order_pow h.monic.ne_zero]
      omega)
  obtain ⟨T,hT,h₀,hh⟩ := hv.leading (by decide) t.ap t.bp t.first t.second rfl (by decide) fm.da
  obtain ⟨a,ha,he⟩ := fm.bracket
  have h₁ := fm.small.low
  have h₂ := fm.large.low
  have ang : Angle f₀ g₀ a := ⟨fm.small.base,fm.large.base,by omega,by omega,ha,he⟩
  obtain ⟨l,hl⟩ := GD.jet_exists (f := f₀) 1 4 (by decide : 0 < 4) fm.jet.base
  intro hz
  rw [hz,zero_mul] at h₀
  exact ht ang hl (fm.missing (w := 0) (p := 1) (j := 1) (d := 3)
    (by decide) (by decide) (by decide) rfl rfl hT h₀ (by simpa using hh) hl)

end Marked

theorem Column.pole [CharZero K] [IsAlgClosed K] (h : Column P Q f J)
    {f' : Polynomial K} (ht : Third K) (hw : Poly P Q 60 f') : f'.coeff 3 ≠ 0 := by
  obtain ⟨B,R,hR,hb,hr⟩ := hw.jet (by decide) (by decide : 0 < 128)
  exact (hr 3 (by decide)).symm.trans_ne (h.signal ht hR hb)

end J2.Fourteen
