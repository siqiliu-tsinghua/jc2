module

public import J2.Five400.Band
public import J2.FourClusters.Curve
public import J2.GD.Jet.Agree

/-! # Five choices of the terminal chart and the finite sum formula -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


structure Point (K : Type*) [Field K] where
  z : K
  U : Plane K
  V : Plane K
  p : K[X]
  d : K
  μ : Plane K → K[X]

structure Valid (P Q : Plane K) (f : K[X]) (J : K) (o : Point K) : Prop where
  t : Terminal P Q o.U o.V o.p o.z (amplitude f 4 o.z) J o.d
  res : Measure o.U o.V 9 64 o.μ

structure Atlas (P Q R : Plane K) (f l : K[X]) (J : K)
    (M : Plane K → K[X]) (o : Fin 5 → Point K) : Prop extends Scene P Q R f l J where
  res : ∀ N, Measure P Q 60 N M
  inj : Function.Injective (fun i => (o i).z)
  roots : ∀ z, z ∈ f.roots.toFinset ↔ ∃ i, (o i).z = z
  sites : ∀ i, Valid P Q f J (o i)

variable {o : Fin 5 → Point K} {b₀ : Point K}

theorem Scene.atlas (g : Scene P Q R f l J) : ∃ M o, Atlas P Q R f l J M o := by
  have hc : Fintype.card ↥f.roots.toFinset = 5 := by
    rw [Fintype.card_coe]
    have he : (∑ _ ∈ f.roots.toFinset, 4 : ℕ) = 20 :=
      (Finset.sum_congr rfl fun _ hz => (g.order hz).symm).trans
        ((GD.degree_sum f).trans g.data.degree)
    rw [Finset.sum_const,smul_eq_mul] at he
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  have ho (i : Fin 5) : ∃ b₀, Valid P Q f J b₀ ∧ b₀.z = (e i).val := by
    obtain ⟨U,V,p,d,h⟩ := g.terminal (e i).property
    obtain ⟨μ,hm⟩ := measure_local h.pair.da (by decide) (N := 64) (by decide) V
    exact ⟨⟨_,U,V,p,d,μ⟩,⟨h,hm⟩,rfl⟩
  choose o hs hz using ho
  obtain ⟨M,hM⟩ := measure_all g.data.table.monic (by decide) Q
  refine ⟨M,o,g,hM,?_,?_,hs⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((hz i).symm.trans (hij.trans (hz j)))
  intro z
  constructor
  · intro hr
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hr⟩
    exact ⟨i,(hz i).trans (congrArg Subtype.val hi)⟩
  rintro ⟨i,rfl⟩
  rw [hz]
  exact (e i).property

omit [CharZero K] [IsAlgClosed K] in
theorem Valid.ne (h : Valid P Q f J b₀) (hj : J ≠ 0) : (b₀.μ 1).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]
  apply h.t.nonzero hj
  simpa only [one_mul] using h.res.read 1 0

namespace Atlas

theorem sum (h : Atlas P Q R f l J M o) (hj : j ≤ 12)
    (hg : j = 12 → ∀ i, (border G).eval (o i).z = 0) :
    (M G).coeff (25+j) = ∑ i, ((o i).μ (pull (o i).p G)).coeff j := by
  have hb : border P = C 1*f^3 := by simpa using h.data.first
  obtain ⟨w,he,hr⟩ := ((h.res 512).read G (25+j)).root_sum (r := 3) (m := 20) hb
    one_ne_zero h.data.monic h.data.degree (by decide) (by decide) (by omega)
  rw [← he]
  symm
  refine Finset.sum_bij (fun i _ => (o i).z) (fun i _ => (h.roots _).mpr ⟨i,rfl⟩)
    (fun _ _ _ _ he => h.inj he) ?_ ?_
  · intro z hz
    obtain ⟨i,rfl⟩ := (h.roots z).mp hz
    exact ⟨i,Finset.mem_univ _,rfl⟩
  intro i _
  have hz := (h.roots _).mpr ⟨i,rfl⟩
  have hv := hr _ ((rootMultiplicity_pos h.data.monic.ne_zero).mp
    ((root_mem h.data.monic.ne_zero).mp hz))
  rw [h.order hz] at hv
  exact (h.sites i).res.eq (h.sites i).t.pair.da (by decide) (by omega)
    ((h.sites i).t.read hj (fun he => hg he i) hv)

omit [CharZero K] [IsAlgClosed K] in
theorem sep (h : Atlas P Q R f l J M o) :
    Function.Injective (fun i => (o i).p.eval 0) := by
  intro i j he
  exact h.inj ((h.sites i).t.root.symm.trans (he.trans (h.sites j).t.root))

end Atlas

end J2.Five400
