module

public import J2.ThreeEightyFour.SeventhClock
public import J2.ThreeEightyFour.ThirdSource
public import J2.Approx.Transport
import J2.CoupledNines.Alternative
import J2.Approx.DoubleTerm

/-! # The common split at relative slope (3m−1)/3 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Sixteenths
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V W H T B : Plane K} {z J u δ : K} {f g F G L : K[X]}
    {m i q : ℕ} {E : ℕ → Plane K → Plane K → Plane K}

/-- The local chart shared by the two columns of degrees 16 and 32. -/
structure Third (m : ℕ) (P Q : Plane K) (z : K) (U V H : Plane K) : Prop where
  path : Shifts 2 3 (m+3) 4 (center z P) (center z Q) U V
  chart : Chart U V 2 3 (4*m) (m+3) 4
  tie : Tie U V 2 3 4 (3*m-1) 3
  cut : Cut 2 3 (4*m) (m+3) 4 (3*m-1) 3 4 10
  split : Split U V H 2 3 4 (3*m-1) 3
  origin : (col H).rootMultiplicity 0 = 1
  orbit : ∃ L : K[X], Orbits (GD.unitLeading (col H)) L 3 1

abbrev ColumnAt (m : ℕ) (P Q : Plane K) (f : K[X]) (J : K) :=
  Exterior 2 3 (4*m) (m+3) (4*m) (10*m) 1 P Q f J

theorem third (hm : m = 4 ∨ m = 8) (h : ColumnAt m P Q f J)
    (h₀ : f.rootMultiplicity 0 = 2) (hz : f.rootMultiplicity z = 4) :
    ∃ U V H, Third m P Q z U V H := by
  have hp : Parent (center z P) 2 (4*m) 2 := by
    have hv := Cluster.index (D := 4*m) (l := [2]) h.monic.ne_zero (by decide : 0 < 2)
      one_ne_zero z (P := center z P) (by rw [border_center,h.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton];rintro _ rfl; exact ⟨0,h₀⟩)
    have ht : GD.common (4*m) [2] = 2 := by rcases hm with rfl|rfl <;> decide
    rwa [ht] at hv
  have he : Sieve.gridEnd 2 3 (4*m) (m+3) 0 1 4 = false := by
    rcases hm with rfl|rfl <;> decide +kernel
  obtain ⟨U,V,H,a,b,d,e,L,path,c,t,k,sp,ho,hl⟩ := h.index.choices hz
    (h.toFace.chart hz (by omega)) hp he
  rw [show (live 2 3 (4*m) (m+3) 2 0 1 4).filter (compatible 2 3 (4*m) (10*m)) =
      [⟨3*m-1,3,4,10,1,[1]⟩] by rcases hm with rfl|rfl <;> decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₁,_⟩ := hl
  rw [h₁] at ho
  exact ⟨U,V,H,path,c,t,k,sp,h₁,L,ho⟩

namespace Third
variable (s : Third m P Q z U V H)
include s

omit [IsAlgClosed K] [CharZero K] in
theorem polynomial :
    ∃ δ : K, δ ≠ 0 ∧ GD.unitLeading (col H) = X^1*(X^3+C δ) := by
  obtain ⟨L,ho⟩ := s.orbit
  obtain ⟨hf,hd,_⟩ := s.split.normalized s.tie
  have hl : L.natDegree = 1 := by have := ho.total;omega
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand ho.pp] at hf
    exact hf
  refine ⟨L.coeff 0,by rw [coeff_zero_eq_eval_zero];exact ho.nz,?_⟩
  have he : L = X+C (L.coeff 0) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl.le]
    rw [show L.coeff 1 = 1 by rw [← hl,hm.coeff_natDegree],map_one,one_mul]
  rw [ho.split]
  conv_lhs => rw [he]
  rw [map_add,expand_X,expand_C]

omit [IsAlgClosed K] [CharZero K] in
theorem equation (hm : m = 4 ∨ m = 8) (h : ColumnAt m P Q f J) :
    localJac 8 12 (focus (3*m-1) 3 8 U) (focus (3*m-1) 3 12 V) =
      MvPolynomial.C (3*J)*x K^10 := by
  have ht := inward_source s.tie.first s.tie.second (s.path.keep (h.toFace.centered z))
  rcases hm with rfl|rfl <;> norm_num at ht <;> rw [← map_mul] at ht <;> exact ht

/-- Translation and shifts preserve the error and its leading row.
On this face the fourth power can only contribute its highest term. -/
theorem error (hT : P-T^4 = x K^(3*m-1)*B)
    (hp : border (focus (3*m-1) 3 8 U) = (C u*(X^1*(X^3+C δ)))^2) :
    amplitude (border B) 5 z = 2*u^2*δ := by
  obtain ⟨φ,hφ,_,hx,hb⟩ := s.path.transport
  have hh := congrArg (fun A => φ (center z A)) hT
  rw [map_sub,map_pow,map_mul,map_pow,show center z (x K) = x K by rw [center,subst_x],
    map_sub,map_pow,map_mul,map_pow,hφ,hx] at hh
  have hu := starts_pow (n := 4) (m := 2) s.chart.first hh s.tie.ap (by decide)
  have hw := hu.power_bound s.chart.first (by decide) (by decide) s.tie.first
    ⟨_,hh⟩ (by omega) s.tie.ap
  have he := hw.inward_power 4
  have ha : 3*(3*m-1)+(3*m-1)*5 = (3*m-1)*(4*2) := by omega
  have h₁ := he.initial_entry s.tie.bp ha
  rw [hw.initial_power,hu.single_column hw s.tie.ap s.tie.coprime (by decide),mul_pow,
    ← pow_mul,← map_pow,coeff_C_mul_X_pow,ite_eq_right (by decide)] at h₁
  have h₂ := s.tie.first.initial_entry s.tie.bp ha
  change (initialCol U (3*m-1) 3 8).coeff 5 = _ at h₂
  change initialCol U (3*m-1) 3 8 = _ at hp
  have hv := congrArg (fun A => entry A (3*m-1) 5) hh
  rw [entry_row,hb,border_center,entry_sub,← h₁,sub_zero,← h₂,hp] at hv
  have hs : (C u*(X^1*(X^3+C δ)))^2 =
      C (u^2)*X^8+C (2*u^2*δ)*X^5+C (u^2*δ^2)*X^2 := by
    simp only [map_mul,map_pow,map_ofNat]
    ring
  rw [amplitude,← hv,hs]
  simp only [coeff_add,coeff_C_mul_X_pow]
  norm_num

theorem response (hm : m = 4 ∨ m = 8) (h : ColumnAt m P Q f J)
    (hz : f.rootMultiplicity z = 4)
    (hT : P-T^4 = x K^(3*m-1)*B)
    (e : CommonRow.Expansion 2 3 E)
    (ht : First (E (4*m) P Q) (10*m) F)
    (hl : Law (4*m) (2*3*(4*m)) ((2+3)*(4*m)-(m+3)) f (10*m) F) :
    amplitude F 14 z * amplitude (border B) 5 z ^ 3 =
      (-32*J/3)*amplitude f 4 z^7 := by
  obtain ⟨hf,hd,hp,hq⟩ := s.split.normalized s.tie
  obtain ⟨δ,hδ,hg⟩ := s.polynomial
  obtain ⟨A,hA,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hA
  have hp' := CoupledNines.head_power s.tie.first s.tie.bp hf hd (u := A.eval z)
    (by rw [s.path.border_eq.1]; exact centered_top h.first hA) hp
  have hq' := CoupledNines.head_power s.tie.second s.tie.bp hf hd (u := A.eval z)
    (by rw [s.path.border_eq.2]; exact centered_top h.second hA) hq
  obtain ⟨G,hG,_,hcoeff⟩ := e.split_at (j := 10) (l := 14) ht hl (by omega)
    hz s.path s.chart s.tie s.cut s.split (p := 0) (by rw [s.origin]; decide)
    (by rw [s.origin]; decide) (by omega) (by omega)
  have hn' := mul_ne_zero (C_ne_zero.mpr hn) hf.ne_zero
  have hx := source_equation e hn' hp' hq' (mul_ne_zero (by norm_num : (3:K) ≠ 0) h.jn)
    (s.equation hm h) hG
  have hy := source_coefficient hδ hn (by rw [hg]) hx
  rw [hg] at hp'
  rw [← hcoeff,s.error hT hp',amplitude_factor hA]
  linear_combination 4*(A.eval z)^6/9*hy

end Third

end J2.ThreeEightyFour.Sixteenths
