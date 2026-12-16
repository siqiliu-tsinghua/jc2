module

public import J2.NineTwelve.Split

/-! # The fivefold origin on the sevenfold cover has nonzero residue -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}



variable [CharZero K] [IsAlgClosed K]

theorem fifth (hj : J ≠ 0)
    (hp : border P = (C u*(X^5*(X^7+C d)))^2)
    (hq : border Q = (C u*(X^5*(X^7+C d)))^3)
    (hs : localJac 48 72 P Q = MvPolynomial.C (7*J)*J2.x K^104)
    (hc : Chart (center 0 P) (center 0 Q) 2 3 24 16 5)
    (hv : Value (center 0 P) (center 0 Q) 10 150 26 v) :
    4*v^4*(u*d) = -(2*J) := by
  have hh : localJac 48 72 (center 0 P) (center 0 Q) =
      MvPolynomial.C (7*J)*J2.x K^104 := by simpa [center] using hs
  have he : C u*(X^5*(X^7+C d)) = (X-C 0)^5*(C u*(X^7+C d)) := by
    rw [map_zero,sub_zero]; ring
  obtain ⟨A,B,R,h,hr,he',hdiv⟩ := hc.contribution hp hq hh (a := 13) (b := 3) (d := 7)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) he hv
  norm_num at h
  apply TwoNinetyFour.amplitude _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hj) hr he' hdiv
  convert h using 1
  ring

theorem power (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity z = 12)
    (h₃ : f.rootMultiplicity t = 3) (hi : Index 2 3 12 57 P Q f i)
    (hv : Value (center z P) (center z Q) 24 180 13 v) :
    ∃ d : K, d ≠ 0 ∧ 4*v^4*(amplitude f 12 z*d) = -(2*J) := by
  obtain ⟨_,U,V,H,L,path,hg,tie,hc,s,h₀,ho,hl'⟩ := force h hz h₃ hi
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized tie
  obtain ⟨d,hδ,hf⟩ := CoupledNines.one_orbit hm ho hl'
  obtain ⟨M,hM,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hM
  have hJ := inward_source tie.first tie.second (path.keep (h.centered z))
  norm_num at hJ
  rw [← map_mul] at hJ
  have hp' := CoupledNines.head_power tie.first tie.bp hm hd
    (u := M.eval z) (by rw [path.border_eq.1]; exact centered_top h.first hM) hp
  have hq' := CoupledNines.head_power tie.second tie.bp hm hd
    (u := M.eval z) (by rw [path.border_eq.2]; exact centered_top h.second hM) hq
  rw [amplitude_factor hM]
  refine ⟨d,hδ,?_⟩
  obtain ⟨B,R,hr,rfl⟩ := (hv.shifts (by decide) path).next (by decide) tie.ap tie.bp
    tie.first tie.second (j := 26) (M := 150) (by decide) (by decide)
  obtain ⟨l,hl,he⟩ := hp
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) hl he
  have hn' := s.col_ne tie.bp
  have hj : Source (focus 5 7 24 U) (focus 5 7 36 V) 48 72 16 := ⟨7*J,hJ⟩
  have ht := hr.select (z := 0) (k := 10) (i := 26)
    (by rw [hb,order_pow hm.ne_zero,GD.unit_order hn',h₀]) (by decide) (by decide)
    (by decide) hj (by
      intro x hx _
      have hs := (s.column_gaps tie.coprime).mass hn' hx
      rw [h₀,s.degree tie.bp] at hs
      rw [hb,order_pow hm.ne_zero,GD.unit_order hn']
      constructor <;> omega)
  rw [hf] at hp' hq'
  exact fifth h.jn hp' hq' hJ (hg.child tie hc s 0 h₀ (by decide)) ht

end J2.NineTwelve
