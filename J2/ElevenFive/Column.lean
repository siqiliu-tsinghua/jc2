module

public import J2.ElevenFive.Cubic
public import J2.Poles.PrincipalPlace
public import J2.GD.SwapResidue
public import J2.Poles.SwapPower
public import J2.Residue.Select
public import J2.Residue.CarryPowers
public import J2.TwoEighty.Level
public import J2.OneForty.Positions

/-! # Isolating the elevenfold terminal and reading the pole of the switched fraction -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

structure Data (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Data 3 5 4 3 12 1 P Q R f J where
  root : f.rootMultiplicity 0 = 11

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 56 3 5 44 12 4 1 4 3 11) :
    ∃ U V R : Plane K, ∃ f J, Data U V R f J := by
  obtain ⟨U,V,R,f,J,g,hk,_⟩ := Poles.input h (γ := 5) rfl rfl
  have hg := g.translate (z^4)
  have hz : (f.comp (X+C (z^4))).rootMultiplicity 0 = 11 := by
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hk]
  obtain ⟨U,V,R,g⟩ := hg.three_level (by decide) rfl (by decide) (z := 0)
    (by rw [hz]; decide) (by rw [hz]; decide)
  exact ⟨_,_,_,_,_,g,hz⟩

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Face 3 5 4 3 12 P Q f J where
  root : f.rootMultiplicity 0 = 11

theorem Data.column (h : Data P Q R f J) : Column P Q f J := ⟨h.toFace,h.root⟩

namespace Column
variable (h : Column P Q f J)
include h

theorem shape : ∃ β : K, β ≠ 0 ∧ f = X^11*(X-C β) := by
  obtain ⟨p,hp,hp'⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hp
  have hm := (monic_X_pow 11).of_mul_monic_left (show (_*p).Monic by rw [← hp]; exact h.monic)
  have hd := h.degree
  rw [hp,(monic_X_pow _).natDegree_mul hm,natDegree_X_pow] at hd
  refine ⟨-p.coeff 0,neg_ne_zero.mpr (by rwa [coeff_zero_eq_eval_zero]),?_⟩
  rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega),← hp]

variable [CharZero K] [IsAlgClosed K]

theorem end_form :
    Tie P Q 3 5 11 1 3 ∧
    ∃ u f₀ g₀, GD.Terminal 3 5 11 3 29 (initialCol P 1 3 33) (initialCol Q 1 3 55)
      f₀ g₀ u (3*J) := by
  obtain ⟨β,hβ,hf⟩ := h.shape
  have ch := h.chart h.root (by decide)
  obtain ⟨U,V,path,h',ht⟩ := ch.forced (a := 1) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  have hh := ht.endForm h' path h.first h.second (h.centered 0) (g := X-C β)
    (by simpa using hf) (d := 1) rfl (by decide) rfl
  simp only [center,map_zero,add_zero,subst_id] at ht hh
  norm_num at hh
  exact ⟨ht,_,hh.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide) rfl⟩

theorem pole {W : Polynomial K} (hs : Poly Q (P^2) 60 W) : W.coeff 4 ≠ 0 := by
  obtain ⟨B,S,hS,hb,hc⟩ := hs.jet (by decide) (by decide : 0 < 120)
  rw [← hc 4 (by decide)]
  obtain ⟨ht,u,f₀,g₀,fm⟩ := h.end_form
  have hr : (border B).rootMultiplicity 0 = 55 := by
    rw [hb,h.second,order_pow h.monic.ne_zero,h.root]
  have hv := hS.select_power hr (by decide) (by decide)
    (i := 4) (by decide) (h.source.swap.power 2) (by
      intro t hn _
      have hw := other_order h.monic.ne_zero h.root hn
      rw [h.degree] at hw
      rw [hb,h.second,order_pow h.monic.ne_zero]
      omega)
  simp only [center,map_zero,add_zero,subst_id] at hv
  have hd : Bound (inward 1 3) P (-((1:ℤ)*↑(33:ℕ))) := ht.first
  obtain ⟨T,hT,h₀,hh⟩ := hv.leading (by decide) (by decide) (by decide) ht.second
    (hd.inward_power 2) rfl (by decide) fm.db
  rw [hd.initial_power] at hh
  obtain ⟨a,ha,he⟩ := fm.bracket
  have h₁ := fm.small.low
  have h₂ := fm.large.low
  have hu := GD.theta_le 5 3 f₀ g₀
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hu
  have hp : Pure f₀ g₀ a := ⟨fm.small.base,fm.large.base,by omega,by omega,ha,he⟩
  obtain ⟨l,hl⟩ := GD.jet_exists (f := f₀) 1 5 (by decide : 0 < 3) fm.jet.base
  intro hv
  rw [hv,zero_mul] at h₀
  exact hp.fourth hl (fm.swap_missing (w := 0) (p := 2) (j := 1) (d := 4)
    (by decide) (by decide) (by decide) (by decide) rfl rfl hT h₀ (by simpa using hh) hl)

end Column

namespace Data
variable (h : Data P Q R f J)
include h

theorem shape : ∃ β : K, β ≠ 0 ∧ f = X^11*(X-C β) := h.column.shape

variable [CharZero K] [IsAlgClosed K]

theorem end_form :
    Tie P Q 3 5 11 1 3 ∧
    ∃ u f₀ g₀, GD.Terminal 3 5 11 3 29 (initialCol P 1 3 33) (initialCol Q 1 3 55)
      f₀ g₀ u (3*J) := h.column.end_form

theorem pole (hs : Table Q (P^2) S 60 72 1) : entry S 4 59 ≠ 0 := by
  rw [← slice_coeff]
  exact h.column.pole hs.poly

end Data

end J2.ElevenFive
