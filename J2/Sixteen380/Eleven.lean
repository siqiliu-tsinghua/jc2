module

public import J2.Sixteen380.Block
public import J2.Poles.WeightValue
public import J2.Minors.Leading
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # The angular coefficients at the unique elevenfold position -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R S H : Plane K} {f g A B l : K[X]}
    {J u v z : K} {i j : ℕ}

open Minors Hankel GD ElevenFive

structure Eleven (P Q R : Plane K) (f : K[X]) (J : K) : Prop
    extends Poles.Data 3 5 4 3 16 5 P Q R f J where
  root : f.rootMultiplicity 0 = 11
  others : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

variable [CharZero K] [IsAlgClosed K]
namespace Eleven

theorem input (h : Branch P Q H z 76 3 5 60 16 4 1 4 3 11) :
    ∃ U V R : Plane K, ∃ f J, Eleven U V R f J := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  refine ⟨_,_,_,_,_,g.translate (z^4),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa)

omit [IsAlgClosed K] in
theorem leading (t : Tie P Q 3 5 11 1 3)
    (ht : Terminal 3 5 11 3 29 (initialCol P 1 3 33) (initialCol Q 1 3 55) f g u J)
    (hl : Jet 1 3 8 f l) (hj : j ≤ 10) (hi : 3*i = 12+j)
    (hv : Value (P^3) (y K^j*Q^2) 99 120 i v) : v = u*l.coeff i := by
  obtain ⟨T,hd,hr,he⟩ := hv.weighted_power_leading (by decide)
    t.ap t.bp t.first (t.second.inward_power 2) (MomentOrder.y_lead K 1 3 j)
    (by omega) (by omega) ht.da
  rw [t.second.initial_power] at he
  have hh : (initialCol P 1 3 (3*11)^3).natDegree = 99 := by rw [natDegree_pow,ht.da]
  exact (Amplitude.of_lead hh (by decide) hd hr he).unique
    (Eleven375.amplitude ht hl (by omega) (by omega) (by omega))

end Eleven

/-- The local calculation at the elevenfold point only needs the translated face. -/
structure ElevenPoint (P Q : Plane K) (f : K[X]) (J : K) : Prop
    extends Face 3 5 4 3 16 P Q f J where
  root : f.rootMultiplicity 0 = 11
  others : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

omit [CharZero K] [IsAlgClosed K] in
theorem Eleven.point (h : Eleven P Q R f J) : ElevenPoint P Q f J :=
  ⟨h.toData.toFace,h.root,h.others⟩

namespace ElevenPoint
variable (h : ElevenPoint P Q f J)
include h

theorem selected (hB : border R = border (P^3)) (hr : Read (P^3) (y K^j*Q^2) R 144 120 g) (hi : i ≤ 7) :
    Value (P^3) (y K^j*Q^2) 99 120 i (g.coeff i) := by
  obtain ⟨T,ht,rfl⟩ := hr
  have hb : border (P^3) = f^9 := by rw [map_pow,h.first,← pow_mul]
  rw [slice_coeff]
  have hh := ht.select_local (z := 0) (i := i) (k := 99)
    (by rw [hB,hb,order_pow h.monic.ne_zero,h.root])
    (by decide) (by decide) (by omega)
  suffices Value (center 0 (P^3)) (center 0 (y K^j*Q^2)) 99 120 i
      (entry T i (144-1)) by simpa [center] using this
  apply hh
  intro t l v ht' hl he hv
  rw [hb,order_pow h.monic.ne_zero] at he
  have := h.others _ ht'
  obtain ⟨_,_,hr,he',rfl⟩ := hv
  by_contra hn
  have hj := (((h.source.power 2).denominator (by decide : 0 < 3)).multiply (y K^j)).centered t
  have := hr.rational_weight hl he' (by omega) hn hj (by omega)
  rw [show l = 9 by omega] at this
  omega

theorem terminal :
    Tie P Q 3 5 11 1 3 ∧ ∃ u f₀ g₀, Terminal 3 5 11 3 29 (initialCol P 1 3 33)
      (initialCol Q 1 3 55) f₀ g₀ u (3*J) := by
  have hc := h.chart h.root (by decide)
  obtain ⟨U,V,path,h',t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 1 3) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hg
  have hf := t.endForm h' path h.first h.second (h.centered 0) hg (d := 1) rfl (by decide) rfl
  simp only [center,map_zero,add_zero,subst_id] at t hf
  norm_num at hf
  exact ⟨t,_,hf.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide) rfl⟩

theorem principal :
    ∃ u l, u ≠ 0 ∧ firstMinor l ≠ 0 ∧ Eleven375.minor l ≠ 0 ∧
      ∀ {j i : ℕ} {v : K}, j ≤ 10 → 3*i ≤ 12+j →
      Value (P^3) (y K^j*Q^2) 99 120 i v → v = if 3*i = 12+j then u*l.coeff i else 0 := by
  obtain ⟨t,u,f₀,g₀,ht⟩ := h.terminal
  obtain ⟨a,ha,he⟩ := ht.bracket
  have hx := ht.small.low
  have hy := ht.large.low
  have hu := theta_le 5 3 f₀ g₀
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hu
  have hp : Pure f₀ g₀ a := ⟨ht.small.base,ht.large.base,by omega,by omega,ha,he⟩
  obtain ⟨l,hl⟩ := jet_exists (f := f₀) 1 8 (by decide : 0 < 3) ht.jet.base
  refine ⟨u,l,ht.unit,nonzero hp hl,Eleven375.nonzero hp hl,?_⟩
  intro j i v hj hi hv
  split
  · exact Eleven.leading t ht hl hj ‹_› hv
  exact MomentOrder.delayed t (p := 3) (q := 2) (by decide) (w := j) le_rfl
    (by omega) (by omega) hv

end ElevenPoint

namespace Eleven
variable (h : Eleven P Q R f J)
include h

theorem selected (hr : Read (P^3) (y K^j*Q^2) (P^3) 144 120 g) (hi : i ≤ 7) :
    Value (P^3) (y K^j*Q^2) 99 120 i (g.coeff i) :=
  h.point.selected rfl hr hi

theorem terminal :
    Tie P Q 3 5 11 1 3 ∧ ∃ u f₀ g₀, Terminal 3 5 11 3 29 (initialCol P 1 3 33)
      (initialCol Q 1 3 55) f₀ g₀ u (3*J) :=
  h.point.terminal

theorem principal :
    ∃ u l, u ≠ 0 ∧ firstMinor l ≠ 0 ∧ Eleven375.minor l ≠ 0 ∧
      ∀ {j i : ℕ} {v : K}, j ≤ 10 → 3*i ≤ 12+j →
      Value (P^3) (y K^j*Q^2) 99 120 i v → v = if 3*i = 12+j then u*l.coeff i else 0 :=
  h.point.principal

end Eleven

end J2.Sixteen380
