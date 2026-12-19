module

public import J2.Residue.Linear
public import J2.Residue.Amplitude
import J2.Twin.Rows

/-! # Comparing two contributions with prescribed full boundary degrees -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q U T B D R S : Plane K} {m n N i : ℕ} {v w : K}

theorem Piece.full_unit (h : Piece P Q B R m N)
    (hd : (border P).natDegree = m) (hm : 0 < m) (hn : 0 < N)
    {V Z : Plane K} (he : P = B*V+x K^N*Z) : IsUnit (border V) := by
  have hp := ne_zero_of_natDegree_gt (hm.trans_eq hd.symm)
  obtain ⟨c,hc,hb⟩ := h.border_scalar hd hp hn
  have ht := border_of_pad he hn
  rw [map_mul,hb] at ht
  rw [← mul_left_cancel₀ h.monic.border_ne ht,isUnit_C,isUnit_iff_ne_zero]
  exact hc

theorem AtIndex.combine (h : AtIndex P Q m N i v) (g : AtIndex U T n N i w)
    (hm : 0 < m) (hn : 0 < n) (hi : i < N)
    (hp : (border P).natDegree = m) (hu : (border U).natDegree = n) :
    AtIndex (P*U) (Q*U+T*P) (m+n) N i (v+w) := by
  obtain ⟨B,R,h,rfl⟩ := h
  obtain ⟨D,S,g,rfl⟩ := g
  obtain ⟨V,H,Z,A,_,he,hq⟩ := h.data
  obtain ⟨W,L,Y,F,_,hf,ht⟩ := g.data
  have hc := h.full_unit hp hm (by omega) he
  have hd := g.full_unit hu hn (by omega) hf
  refine ⟨B*D,R*D+S*B,⟨h.monic.mul g.monic,?_,
    V*W,H*W+L*V,Z*U+B*V*Y,A*U+(R*V+H*B)*Y+F*P+(S*W+L*D)*Z,?_,?_,?_⟩,?_⟩
  · exact ((h.low.mul g.monic.bound).mono (by omega)).add
      ((g.low.mul h.monic.bound).mono (by omega))
  · rw [map_mul (border (K := K)) V W]
    obtain ⟨u,hu'⟩ := hc.mul hd
    exact ⟨0,↑u⁻¹,by rw [← hu']; simp⟩
  · linear_combination U*he+B*V*hf
  · linear_combination U*hq+(R*V+H*B)*hf+P*ht+(S*W+L*D)*he
  rw [← coeffX_coeff,coeffX_add,coeff_add,coeffX_coeff,coeffX_coeff,← slice_coeff,
    cross h.low g.monic hm,slice_coeff,add_comm m n,← slice_coeff (S*B),
    cross g.low h.monic hn,slice_coeff]

theorem AtIndex.leading (h : AtIndex P Q m N i v) (hm : 0 < m) (hi : i < N)
    (hd : (border P).natDegree = m) (hq : x K^i ∣ Q) :
    Amplitude (border P) (coeffX Q i) v := by
  obtain ⟨B,R,h,rfl⟩ := h
  obtain ⟨T,he⟩ := hq
  have hp := ne_zero_of_natDegree_gt (hm.trans_eq hd.symm)
  obtain ⟨A,u,hu,_,hA,hr,hdiv⟩ := h.lead_coeff hi hd hp
    (by rw [mul_zero,sub_zero,he] : Q-P*0 = x K^i*T)
  refine ⟨A,?_,?_,?_⟩
  · rw [hd]
    by_cases hz : A = 0
    · simpa [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr hA
  · rw [hr,← coeff_natDegree,hd,hu]
  rw [he,coeffX_of_pad]
  exact hdiv

theorem AtIndex.reflect_odd (h : AtIndex P Q m N i v) (hm : 0 < m) (hn : Even N)
    (hi : i%2 = 1) : AtIndex (mirror P) (mirror Q) m N i v := by
  obtain ⟨B,R,h,rfl⟩ := h
  refine ⟨_,_,h.reflect hn,?_⟩
  rw [reflect_entry,(show Even (m+(i+(m-1))) from Nat.even_iff.mpr (by omega)).neg_one_pow,one_mul]

theorem AtIndex.reflection (h : AtIndex P Q m N i v) (hm : 0 < m) (hn : Even N)
    (hi : i%2 = 1) (hl : i < N) (hd : (border P).natDegree = m)
    (he : border (mirror P) = border P)
    (hp : x K^i ∣ P-mirror P) (hq : x K^i ∣ Q+mirror Q) :
    Amplitude (border P^2)
      (border P*coeffX (Q+mirror Q) i-coeffX (P-mirror P) i*border Q) (2*v) := by
  have hh := h.combine (h.reflect_odd hm hn hi) hm hm hl hd (by rwa [he])
  obtain ⟨U,hu⟩ := hp
  obtain ⟨T,ht⟩ := hq
  have hw : Q*mirror P+mirror Q*P = x K^i*(P*T-U*Q) := by
    linear_combination P*ht-Q*hu
  have ha := hh.leading (by omega) hl
    (by rw [map_mul,he,← pow_two,natDegree_pow,hd,two_mul]) ⟨_,hw⟩
  rw [hw,map_mul,he,← pow_two,coeffX_of_pad,map_sub,map_mul,map_mul,← two_mul] at ha
  rwa [hu,ht,coeffX_of_pad,coeffX_of_pad]

end J2.Residue
