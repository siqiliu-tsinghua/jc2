module

public import J2.Residue.PowerEquality
public import J2.MomentOrder.Lower
public import J2.RationalMinors.Jet
public import J2.Transfer.Arc

/-! # Directional source of a quotient of powers of a Keller pair -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q : Plane K} {a b : ℤ} {m k E : ℕ}

def Powered (P Q : Plane K) : Prop :=
  ∃ (U V : Plane K) (p q : ℕ), Keller U V ∧ 0 < p ∧ P = U^p ∧ Q = V^q

theorem linear (hj : Keller P Q) : Powered P Q :=
  ⟨P,Q,1,1,hj,by decide,(pow_one _).symm,(pow_one _).symm⟩

theorem Powered.translate (h : Powered P Q) (z : K) :
    Powered (translateX z P) (translateX z Q) := by
  obtain ⟨U,V,p,q,hj,hp,rfl,rfl⟩ := h
  exact ⟨_,_,p,q,(translateX_keller z).comp hj,hp,map_pow _ _ _,map_pow _ _ _⟩

variable {U V R S : Plane K} {D d p : ℕ}

/-- A polynomial in the two given coordinates, presented term by term. -/
inductive Mix (U V : Plane K) : Plane K → Prop
  | term (c : K) (l n : ℕ) : Mix U V (MvPolynomial.C c*(U^l*V^n))
  | add {R S : Plane K} : Mix U V R → Mix U V S → Mix U V (R+S)

theorem Mix.translate (h : Mix U V Q) (z : K) :
    Mix (translateX z U) (translateX z V) (translateX z Q) := by
  induction h with
  | term c l n =>
    rw [map_mul,map_mul,map_pow,map_pow,translateX,subst_C]
    exact .term _ _ _
  | add _ _ t u => rw [map_add]; exact .add t u

theorem Mix.fill (h : Mix U V Q) (hu : Bound (dir a b) U D) (hv : Bound (dir a b) V d)
    (ho : Moment.Order (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a)) :
    ∃ f : ℕ, ∀ F : ℕ, f ≤ F → Bound (dir a b) Q F ∧
      Octuple363.Fill (reindex (dir a b) D 1 U) D F (b+a) (reindex (dir a b) F 1 Q) := by
  induction h with
  | term c l n =>
    refine ⟨l*D+n*d,?_⟩
    intro F hF
    have he : (l:ℤ)*D+n*d ≤ F := by exact_mod_cast hF
    have hw := ((hu.pow l).mul (hv.pow n)).C_mul c
    refine ⟨hw.mono he,?_⟩
    rw [hw.reindex_raise he,reindex_C_mul,(hu.pow l).reindex_mul (hv.pow n),
      hu.reindex_pow,hv.reindex_pow,mul_comm (MvPolynomial.C c),← mul_assoc,← mul_assoc]
    exact .term _ _ _ _ _ ho (by omega)
  | add _ _ t u =>
    obtain ⟨f,hf⟩ := t
    obtain ⟨g,hg⟩ := u
    refine ⟨max f g,?_⟩
    intro F hF
    obtain ⟨a₁,a₂⟩ := hf F (by omega)
    obtain ⟨b₁,b₂⟩ := hg F (by omega)
    exact ⟨a₁.add b₁,by rw [map_add]; exact a₂.add b₂⟩

def Mixed (P Q : Plane K) : Prop :=
  ∃ (U V : Plane K) (p : ℕ), Keller U V ∧ 0 < p ∧ P = U^p ∧ Mix U V Q

theorem Powered.mixed (h : Powered P Q) : Mixed P Q := by
  obtain ⟨U,V,p,q,hj,hp,rfl,rfl⟩ := h
  exact ⟨U,V,p,hj,hp,rfl,by simpa using Mix.term (U := U) (V := V) (1:K) 0 q⟩

theorem Mixed.translate (h : Mixed P Q) (z : K) :
    Mixed (translateX z P) (translateX z Q) := by
  obtain ⟨U,V,p,hj,hp,rfl,hm⟩ := h
  exact ⟨_,_,p,(translateX_keller z).comp hj,hp,map_pow _ _ _,hm.translate z⟩

private theorem chart_data (hj : Keller U V) (hp' : 0 < p) (hp : Bound (dir a b) (U^p) E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice (U^p) m).coeff k ≠ 0) :
    ∃ D d : ℕ, E = p*D ∧ Bound (dir a b) U D ∧ Bound (dir a b) V d ∧
      Moment.Order (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a) := by
  have hn : U ≠ 0 := by
    intro hu
    have ht := hj.pos_left
    simp [hu] at ht
  obtain ⟨t,ht⟩ := top_exists (dir a b) hn
  have hE : (p:ℤ)*t = E := by
    apply ((ht.pow p).le hp).antisymm
    rw [slice_coeff] at hk
    have hh := (ht.pow p).bound (idx k m) (MvPolynomial.mem_support_iff.mpr hk)
    rwa [wt_dir,idx_left,idx_right,he] at hh
  have hpos : 0 ≤ t :=
    nonneg_of_mul_nonneg_right (by rw [hE]; omega : 0 ≤ (p:ℤ)*t) (by omega)
  let D := t.toNat
  have hu : Bound (dir a b) U D := ht.bound.mono (by unfold D; omega)
  have heq : E = p*D := by
    unfold D
    exact_mod_cast (by rw [Nat.cast_mul,Int.toNat_of_nonneg hpos,hE] : (E:ℤ) = ↑(p*t.toNat:ℕ))
  obtain ⟨w,hw⟩ := bound_exists V (dir a b)
  let d := w.toNat
  have hv : Bound (dir a b) V d := hw.mono (by unfold d; omega)
  have hs : Source (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a) := by
    simpa using (jac_source hj).dir_change (by decide) hu hv (by simp) (by simp)
  have ho : Moment.Order (reindex (dir a b) D 1 U) (reindex (dir a b) d 1 V) D d (b+a) := by
    obtain ⟨J,hJ⟩ := hs
    rw [Moment.Order,hJ]
    exact dvd_mul_left _ _
  exact ⟨D,d,heq,hu,hv,ho⟩

theorem Mixed.chart (hj : Mixed P Q) (hp : Bound (dir a b) P E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0) :
    ∃ F : ℕ, Bound (dir a b) Q F ∧
      Octuple363.Packet (reindex (dir a b) E 1 P) (reindex (dir a b) F 1 Q) E F (b+a) := by
  obtain ⟨U,V,p,hj,hp',rfl,hm⟩ := hj
  obtain ⟨D,d,heq,hu,hv,ho⟩ := chart_data hj hp' hp he hk
  obtain ⟨f,hf⟩ := hm.fill hu hv ho
  obtain ⟨hb,hs⟩ := hf f le_rfl
  exact ⟨f,hb,_,_,_,hp',by rw [heq,Nat.cast_mul,hu.reindex_pow],heq,hs⟩

theorem Powered.chart (hj : Powered P Q) (hp : Bound (dir a b) P E)
    (he : (k:ℤ)*a+m*b = E) (hk : (slice P m).coeff k ≠ 0) :
    ∃ F : ℕ, Bound (dir a b) Q F ∧
      Moment.Ratio (reindex (dir a b) E 1 P) (reindex (dir a b) F 1 Q) E F (b+a) := by
  obtain ⟨U,V,p,q,hj,hp',rfl,rfl⟩ := hj
  obtain ⟨D,d,heq,hu,hv,ho⟩ := chart_data hj hp' hp he hk
  refine ⟨d*q,?_,?_⟩
  · rw [Nat.cast_mul,mul_comm]
    exact hv.pow q
  rw [heq,Nat.cast_mul,Nat.cast_mul,mul_comm (d:ℤ),hu.reindex_pow,hv.reindex_pow]
  exact (ho.power q).denominator hp'

end J2.RationalMinors
