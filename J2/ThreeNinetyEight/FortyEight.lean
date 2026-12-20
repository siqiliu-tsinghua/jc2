module

public import J2.ThreeNinetyEight.ThirtyTwoRead
public import J2.MomentOrder.Chart
public import J2.Residue.Linear
public import J2.Residue.Sharp
public import J2.Poles.Column
import J2.Poles.Forced

/-! # The equality case at the fourfold root and the three odd probes -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
namespace ThirtyTwo
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L : K[X]} {i j k m n : ℕ}

private theorem light (hs : Source P Q 24 36 2) (hi : i < 15)
    (hv : Value P (G*Q) 8 128 i v) : v = 0 := by
  obtain ⟨_,_,ht,hb,hr⟩ := hv
  by_contra hc
  have := ht.power_weight (by decide) hb (by omega : i+2*24 < 128) (hr.trans_ne hc)
    (hs.multiple G) (by decide)
  omega

/-- At equality the first integral zoom is forced. An additional factor of
the vertical variable now gives a strict weight inequality. -/
private theorem lightEdge (hs : Source P Q 24 36 2)
    (hv : Value P (y K*(G*Q)) 8 128 15 v) : v = 0 := by
  by_contra hn
  have hp : Bound (inward 1 1) P (-((1:ℤ)*(8:ℕ))) := by
    obtain ⟨_,_,ht,hb,hr⟩ := hv
    rw [← mul_assoc] at ht
    exact ht.power_sharp (by decide) hb (by decide : 15+2*24 < 128) (hr.trans_ne hn)
      (hs.multiple _) (by decide) (by decide) (by decide)
  have hz : zoom 1 1 (y K*(G*Q)) = x K^1*(y K*zoom 1 1 (G*Q)) := by
    rw [map_mul,zoom,subst_y,mul_assoc]
  obtain ⟨B,R,ht,hr⟩ := hv.zoom_to (by decide) (by decide) (by decide) hp hz
    (j := 21) (M := 64) rfl (by decide)
  obtain ⟨z,k,_,_,hk,hl,_,hw,hb,he⟩ := ht.pole (by decide) (by decide : 21 < 64) (hr.trans_ne hn)
  have hs' := hs.change (by decide) (k := 8) (a := 1) (b := 1) (by decide) hp
  rw [map_mul (zoom 1 1),← mul_assoc] at hw
  have hh := hw.power_weight hk hb (by decide : 21+2*16 < 64) he
    ((hs'.multiple (y K*zoom 1 1 G)).centered z) (by omega)
  omega

private theorem cancel (hs : Source P Q 24 36 2)
    (h₅ : Value P ((y K-MvPolynomial.C z)^5*Q) 8 128 15 v)
    (h₆ : Value P ((y K-MvPolynomial.C z)^6*Q) 8 128 15 0) (hz : z ≠ 0) : v = 0 := by
  have hv := h₆.add (h₅.pad z 0)
  rw [zero_add,pow_zero,one_mul,show (y K-MvPolynomial.C z)^6*Q+
      MvPolynomial.C z*((y K-MvPolynomial.C z)^5*Q) =
      y K*((y K-MvPolynomial.C z)^5*Q) by ring] at hv
  exact (mul_eq_zero.mp (lightEdge hs hv)).resolve_left hz

structure Layer (P Q R : Plane K) (f : K[X]) (J z : K) : Prop extends
    Data 2 3 12 2 36 4 P Q R f J where
  nz : z ≠ 0
  form : f = X^4*(X-C z)^32

omit [CharZero K] [IsAlgClosed K] in
theorem Layer.split (h : Layer P Q R f J z) (hi : i < 128)
    (hv : AtIndex P (vertical ((X-C z)^j)*Q) 72 128 i v) :
    ∃ u w, Value (center z P) (y K^j*center z Q) 64 128 i u ∧
      Value P ((y K-MvPolynomial.C z)^j*Q) 8 128 i w ∧ v = u+w := by
  have hb : border P = C (1:K)*((X-C z)^64*(X-C 0)^8) := by
    rw [h.first,h.form,map_one,one_mul,map_zero,sub_zero,mul_pow,← pow_mul,← pow_mul,mul_comm]
  obtain ⟨u,w,hu,hw,he⟩ := hv.split (k := 64) (l := 8) (by decide) (by decide) hi
    one_ne_zero h.nz hb
  have hc : center z (vertical (X-C z)) = y K := by
    rw [map_sub,vertical_X,vertical_C]; simp [center]
  rw [map_mul,map_pow,map_pow,hc] at hu
  rw [map_pow,map_sub,vertical_X,vertical_C] at hw
  exact ⟨u,w,hu,by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw,he⟩

theorem Layer.top (h : Layer P Q R f J z) (g : First (center z P) (center z Q) H L)
    (hi : 37+j < 3*i) (hj : j ≤ 6) :
    AtIndex P (vertical ((X-C z)^j)*Q) 72 128 i 0 := by
  have hp : Level (dir 1 4) P 72 := h.table.first
  have hq : Level (dir 1 4) Q 108 := h.table.second
  have hd : (border P).natDegree = 72 := by rw [h.first,natDegree_pow,h.degree]
  rw [← pow_one Q]
  refine MomentOrder.power_top h.source (by decide) hp hq hd (by decide) (by decide)
    (E' := 264) (F' := 396) rfl rfl (by decide) (d := j)
    (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]) ((monic_X_sub_C z).pow j) (by omega) ?_
  intro p h₁ k hk
  refine ⟨(X-C z)^p,(monic_X_sub_C z).pow p,by rw [natDegree_pow,natDegree_X_sub_C,mul_one],
    fun v hv => ?_⟩
  rw [pow_one] at hv
  obtain ⟨u,w,hu,hw,rfl⟩ := h.split (by omega) hv
  rw [g.early (by omega) hu (by omega),light h.source (by omega) hw,add_zero]

theorem Layer.fifth (h : Layer P Q R f J z) (g : First (center z P) (center z Q) H L) :
    Value (center z P) (y K^5*center z Q) 64 128 15 0 := by
  obtain ⟨v,w,hv,hw,he⟩ := h.split (by decide) (h.top g (i := 15) (j := 5) (by decide) (by decide))
  obtain ⟨v',w',hv',hw',he'⟩ := h.split (by decide) (h.top g (i := 15) (j := 6) (by decide) (by decide))
  rw [g.early (by decide) hv' (by decide),zero_add] at he'
  rw [← he'] at hw'
  rw [cancel h.source hw hw' h.nz,add_zero] at he
  rwa [he]

theorem Layer.exclude (h : Layer P Q R f J z) (hz : f.rootMultiplicity z = 32) : False := by
  obtain ⟨H,L,g⟩ := first (h.chart hz (by decide))
  apply g.exclude
  intro j hj
  by_cases he : 2 ∣ j+1
  · refine ⟨0,?_,fun _ => rfl⟩
    by_cases hd : j = 5
    · subst j; exact h.fifth g
    obtain ⟨v,w,hv,hw,ha⟩ := h.split (by omega)
      (h.top g (i := (25+j)/2) (j := j) (by omega) (by omega))
    rw [light h.source (by omega) hw,add_zero] at ha
    rwa [ha]
  obtain ⟨B,T,hT,_⟩ := prepared (by rw [h.first]; exact h.monic.pow 2)
    (m := 72) (by rw [h.first,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 128) (vertical ((X-C z)^j)*Q)
  obtain ⟨v,w,hv,_,_⟩ := h.split (i := (25+j)/2) (j := j) (by omega) ⟨_,_,hT,rfl⟩
  exact ⟨v,hv,fun hd => (he hd).elim⟩

end ThirtyTwo

open Polynomial Poles GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem track48 (g : Routed P Q H z 2 3 96 36 96 36 3 1 12 2 32 ⟨96,6,[]⟩) : False := by
  obtain ⟨U,V,W,F,J,h,hw,h₀,_⟩ := input_column g.toBranch (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 96 36 3 1 12 2 32).corners 2 3 =
    [(0,[32])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have he : F.rootMultiplicity 0 = 4 := by
    rw [h₀,← unit_order g.col_ne,(g.toBranch.column_positions ho).order_zero,← Opposite.masses_total,hc.2]
    rfl
  have hn := pow_ne_zero 3 g.root_ne
  have ht : ThirtyTwo.Layer U V W F J (z^3) :=
    ⟨h,hn,two_roots h.monic hn h.degree he hw⟩
  exact ht.exclude hw

end J2.ThreeNinetyEight
