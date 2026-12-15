module

public import J2.Residue.RootSum
public import J2.Moment.SecondOrder
public import J2.GD.Flux.Transport

/-! # Linear polynomial tests on a specified finite factor -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical

/-- A reading with a specified monic factor on the special fibre. -/
def Probe (P Q : Plane K) (f : K[X]) (m N i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P Q B R m N ∧ border B = f ∧ entry R i (m-1) = v

namespace Probe

theorem add (h : Probe P Q f m N i v) (g : Probe P T f m N i w) :
    Probe P (Q+T) f m N i (v+w) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨D,S,g,hd,rfl⟩ := g
  exact ⟨B,R+S,h.plus g (hb.trans hd.symm),hb,entry_add ..⟩

theorem scale (h : Probe P Q f m N i v) (a : K) :
    Probe P (MvPolynomial.C a*Q) f m N i (a*v) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  exact ⟨B,MvPolynomial.C a*R,⟨h.monic,h.low.C_mul _,V,MvPolynomial.C a*H,Z,
    MvPolynomial.C a*T,hc,hp,by linear_combination MvPolynomial.C a*hq⟩,hb,entry_scale ..⟩

theorem apply_poly {a : ℕ → K} (h : ∀ p ≤ d, Probe P (y K^p*Q) f m N i (a p))
    (hg : g.natDegree ≤ d) :
    Probe P (vertical g*Q) f m N i (∑ p ∈ Finset.range (d+1), g.coeff p*a p) := by
  have he : vertical g*Q = ∑ p ∈ Finset.range (d+1),
      MvPolynomial.C (g.coeff p)*(y K^p*Q) := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hg)]
    simp only [map_sum,Finset.sum_mul,map_mul,vertical_C,map_pow,vertical_X,mul_assoc]
  rw [he]
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p ≤ d) →
      Probe P (∑ p ∈ s, MvPolynomial.C (g.coeff p)*(y K^p*Q)) f m N i
        (∑ p ∈ s, g.coeff p*a p) from this _ fun _ hp => Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using (h 0 (by omega)).scale 0
  | @insert p s hp ih =>
    intro hs
    rw [Finset.sum_insert hp,Finset.sum_insert hp]
    exact ((h p (hs _ (Finset.mem_insert_self ..))).scale _).add
      (ih fun t ht => hs t (Finset.mem_insert_of_mem ht))

theorem zero_poly (h : ∀ p < d, Probe P (y K^p*Q) f m N i 0)
    (hg : g.natDegree < d) : Probe P (vertical g*Q) f m N i 0 := by
  simpa using apply_poly (d := g.natDegree) (a := fun _ => (0 : K))
    (fun p hp => h p (by omega)) (g := g) le_rfl

theorem roots [IsAlgClosed K] (h : Probe P Q f m N i v) (hm : 0 < m) (hi : i < N) :
    ∃ a : K → K, (∑ z ∈ f.roots.toFinset, a z) = v ∧
      ∀ z ∈ f.roots.toFinset,
        Value (center z P) (center z Q) (f.rootMultiplicity z) N i (a z) := by
  obtain ⟨B,R,h,rfl,rfl⟩ := h
  have hf := h.monic.border_monic
  have hd := h.monic.border_degree
  have ht : ((border B).roots.toFinset.toList.map
      (fun z => (border B).rootMultiplicity z)).sum = m := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,GD.degree_sum,hd]
  have hu : Piece P Q B R (1*m) N := by simpa
  obtain ⟨a,ha,hw⟩ := hu.all_roots (pow_one _).symm hf hd (by decide) hm hi
    (Finset.nodup_toList _) (fun _ hz => (GD.root_mem hf.ne_zero).mp (Finset.mem_toList.mp hz)) ht
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,one_mul] at ha
  exact ⟨a,ha,fun z hz => by simpa only [one_mul] using hw _ (Finset.mem_toList.mpr hz)⟩

end Probe

variable {a : K → ℕ → K} [IsAlgClosed K]

def Readings (P Q : Plane K) (f : K[X]) (N i d : ℕ) (a : K → ℕ → K) : Prop :=
  ∀ z ∈ f.roots.toFinset, ∀ p ≤ d,
    Value (center z P) (y K^p*center z Q) (f.rootMultiplicity z) N i (a z p)

theorem readings {b : ℕ → K} (h : ∀ p ≤ d, Probe P (y K^p*Q) f m N i (b p))
    (hm : 0 < m) (hi : i < N) :
    ∃ a, Readings P Q f N i d a := by
  have hv (z : K) (p : ℕ) : ∃ v : K, z ∈ f.roots.toFinset → p ≤ d →
      Value (center z P) (y K^p*center z Q) (f.rootMultiplicity z) N i v := by
    by_cases hp : p ≤ d
    · obtain ⟨w,_,hw⟩ := (Probe.apply_poly h
        (g := (X-C z)^p) (by simpa)).roots hm hi
      refine ⟨w z,fun hz _ => ?_⟩
      simpa only [map_mul,center_vertical,pow_comp,sub_comp,X_comp,C_comp,
        add_sub_cancel_right,map_pow,vertical_X] using hw z hz
    exact ⟨0,fun _ he => (hp he).elim⟩
  choose a ha using hv
  exact ⟨a,fun z hz p hp => ha z p hz hp⟩

/-- The test of a polynomial is the sum of the tests of its Taylor
polynomials at the different centers. -/
theorem Readings.sum (h : Readings P Q f N i d a) (hm : 0 < m) (hi : i < N)
    (hw : Probe P (vertical g*Q) f m N i v) (hg : g.natDegree ≤ d) :
    (∑ z ∈ f.roots.toFinset, ∑ p ∈ Finset.range (d+1),
      (g.comp (X+C z)).coeff p*a z p) = v := by
  obtain ⟨w,he,hw⟩ := hw.roots hm hi
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro z hz
  have hv := hw z hz
  rw [map_mul,center_vertical] at hv
  exact Value.unique (Probe.apply_poly (a := a z) (f := X^f.rootMultiplicity z)
    (fun p hp => h z hz p hp) (g := g.comp (X+C z)) (by simpa [natDegree_comp])) hv hi

end J2.MomentOrder
