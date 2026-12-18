module

public import J2.Cubic90.Input
public import J2.Octuple.Rows

/-! # The three nonzero moving residues at eightfold sites -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

open Octuple
variable [CharZero K] [IsAlgClosed K]

theorem eight (h : Data90 P Q R f J) (hz : f.rootMultiplicity z = 8) :
    ∃ p : K[X], p.eval 0 = z ∧ Cell P Q z 16 p 33 40 := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,path,hc₁,tie⟩ := hc.forced (by decide +kernel)
    (by decide : Nat.Coprime 11 3) rfl
  obtain ⟨F,h₀,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at h₀
  have he := tie.endForm hc₁ path h.first h.second (h.centered z) h₀ (d := 2) rfl (by decide) rfl
  obtain ⟨α,L,hL⟩ := path.drift
  refine ⟨C z+C α*X+X^2*L,by simp,?_⟩
  intro G i j v hj _ hd hv hi
  obtain ⟨W,hW,c,hc,hb⟩ := hd.travel tie.ap tie.bp (travel 11 3 z α L)
  rcases lt_or_ge (3*i) (99+11*j) with hlt|hge
  · have hv' := hL.early hv (by decide) tie.ap tie.bp tie.first tie.second
      (d := 11*j) ⟨_,hW⟩ (by omega) (by omega)
    rw [hv']
    simp; omega
  obtain ⟨rfl,rfl⟩ : i = 33 ∧ j = 0 := by omega
  obtain ⟨D,hD,hc',ht⟩ := hL.leading hv (by decide) tie.ap tie.bp tie.first tie.second
    hW rfl (by decide) he.da
  rw [pow_zero,one_mul,hb] at ht
  obtain ⟨a,b,t,d,e,ha⟩ := Eightfold.Angle.representation he hn
  obtain ⟨hr,hs⟩ := rows he hn ha
  have hq := trace0 he hn ha hr (v := v) (c := c)
    ⟨D,hD,hc',by rw [pow_zero,one_mul]; exact ht⟩
  have hJ : (↑(3:ℕ):K)*J/↑(2:ℕ) ≠ 0 := by norm_num [h.jn]
  exact iff_of_true (hq.trans_ne (mul_ne_zero (mul_ne_zero hc hn) (hs.nonzero hJ).1))
    ⟨rfl,rfl⟩

end J2.Cubic90
