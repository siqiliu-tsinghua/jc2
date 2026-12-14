module

public import J2.TwoFifty.Equality
public import J2.TwoFifty.Pairs
public import J2.TwoFifty.FiveResidue

/-! # The order 31 swapped coefficient at the octuple point of type 4 to 5 -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : Polynomial K} {J w : K}

structure OctupleFace (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  face : Face 4 5 22 11 8 P Q f J
  zero : f.rootMultiplicity 0 = 5
  other : ∀ z, z ≠ 0 → f.rootMultiplicity z ≤ 1

structure Octuple (P Q H : Plane K) : Prop where
  chart : Chart P Q 4 5 10 4 8
  tie : Tie P Q 4 5 8 1 3
  cut : Cut 4 5 10 4 8 1 3 22 11
  split : Split P Q H 4 5 8 1 3
  zero : (GD.unitLeading (col H)).rootMultiplicity 0 = 5
  other : ∀ z, z ≠ 0 → (GD.unitLeading (col H)).rootMultiplicity z ≤ 1

theorem octuple_split (h : Chart P Q 4 5 10 4 8) : ∃ H, Octuple P Q H := by
  obtain ⟨H,L,t,u,s,_,ho,hm⟩ := Cluster.unique_split h (n := 10) (fun _ _ hv _ => hv)
    (by decide +kernel) (a := 1) (b := 3) (d := 22) (e := 11) (j := 5) (l := [1])
    (by decide +kernel) (by decide)
  refine ⟨H,h,t,u,s,ho.order_zero,?_⟩
  intro z hz
  rw [ho.order hz]
  by_contra! hh
  have h' := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega :
    0 < L.rootMultiplicity (z^3)),rfl⟩
  simp [hm] at h'
  omega

abbrev lower (P : Plane K) := focus 1 3 (4*8) P
abbrev upper (Q : Plane K) := focus 1 3 (5*8) Q

omit [IsAlgClosed K] in
theorem Octuple.scale (o : Octuple P Q H) :
    ∃ a b J : K, a ≠ 0 ∧ b ≠ 0 ∧ OctupleFace (MvPolynomial.C a*lower P)
      (MvPolynomial.C b*upper Q) (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child o.chart o.tie o.cut o.split
  exact ⟨_,_,_,ha,hb,hf,o.zero,o.other⟩

theorem OctupleFace.nonzero (o : OctupleFace P Q f J) (he : AtIndex Q (P^2) 40 400 68 0) :
    False := by
  obtain ⟨B,T,hT,ht⟩ := he
  have h := o.face
  have hb := hT.border_of_degree (by decide) (h.monic.pow 5) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.second])
  have hu (z : K) : (border B).rootMultiplicity z = 5*f.rootMultiplicity z := by
    rw [hb,order_pow h.monic.ne_zero]
  have hv := hT.select_power (i := 68) (z := 0) (k := 25) (by rw [hu,o.zero])
    (by decide) (by decide) (by decide) (h.source.swap.power 2) (by
      intro z hz _
      rw [hu]
      have := o.other z hz
      norm_num
      omega)
  rw [ht,map_pow] at hv
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [o.zero] at hF
  obtain ⟨U,V,path,g,t⟩ := (h.chart o.zero (by decide)).forced (a := 17) (b := 4)
    (by decide +kernel) (by decide) rfl
  have hl := t.endForm g path h.first h.second (h.centered 0) hF (d := 3) rfl (by decide) rfl
  obtain ⟨T,hT,hr,hdiv⟩ := (hv.power_path (by decide) path).leading
    (by decide) t.ap t.bp t.second (t.first.inward_power 2) rfl (by decide) hl.db
  rw [t.first.initial_power] at hdiv
  obtain ⟨f,g,hh⟩ := hl.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 11) rfl
  exact hh.swapped_nonzero (j := 1) (i := 2) FiveResidue.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) (hr.trans (zero_mul _))

theorem Octuple.nonzero (o : Octuple P Q H) (hv : Value Q (P^2) 40 250 31 0) : False := by
  obtain ⟨a,b,J,_,hb,hf⟩ := o.scale
  have he := hv.next_power (j := 68) (M := 400) (by decide) o.tie.ap o.tie.bp
    o.tie.first o.tie.second (by decide) (by decide)
  apply hf.nonzero
  rw [mul_pow,← map_pow]
  exact he.scale_zero hb (a^2)

end J2.TwoFifty
