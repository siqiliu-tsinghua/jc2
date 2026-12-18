module

public import J2.Eleven375.Angle
public import J2.Eleven375.Select

/-! # The ratio 3 to 5 with a simple orbit beside the elevenfold contact -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H T R S : Plane K} {z J a b u v : K} {f g l A B W : K[X]} {i j d w : ℕ}
omit [CharZero K] [IsAlgClosed K] in
private theorem amplitude_zero {M : K[X]} (hd : A.natDegree = 33)
    (hr : M.degree < 99) (he : M.coeff 98 = 0) (hv : A^3 ∣ B-M) :
    Amplitude (A^3) B 0 := by
  have ha : (A^3).natDegree = 99 := by rw [natDegree_pow,hd]
  refine ⟨M,?_,by rw [ha,zero_mul]; exact he,hv⟩
  rw [ha]
  by_cases hx : M = 0
  · rw [hx,natDegree_zero]; decide
  exact (natDegree_lt_iff_degree_lt hx).mpr hr

theorem exclude (g : Branch P Q H z 75 3 5 60 15 5 1 15 4 11) : False := by
  obtain ⟨P,Q,R,f,p,J,h⟩ := input g
  obtain ⟨U,V,path,h',t⟩ := (h.chart h.root (by decide)).forced (a := 4) (b := 3)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,T,ht⟩ := path.carry_powers
  have hc : Carry (center (z^5) (P^3)) (center (z^5) (Q^2)) (U^3) (V^2) a T := by
    rw [map_pow,map_pow]
    exact ht 3 2
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero (z^5)
  rw [h.root] at hF
  have form := t.endForm h' path h.first h.second (h.centered _) hF (d := 1) rfl (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 29) rfl
  obtain ⟨c,G,L,W,Z,hg,hl,hg',hl',hw,hz,hw',hz'⟩ := tests h.base h.nz a (zoom 4 3 T)
  apply incompatible hterm c
  · obtain ⟨D,hd,hr,hdiv⟩ := hc.leading
      (h.select (i := 24) (d := 7) hg (by decide) (by decide) (by decide) hg')
      (by decide) t.ap t.bp (t.first.inward_power 3) (t.second.inward_power 2) hw rfl
      (by decide) (by rw [t.first.initial_power,natDegree_pow,form.da])
    rw [hw',t.first.initial_power,t.second.initial_power] at hdiv
    exact amplitude_zero form.da hd (hr.trans (zero_mul _)) hdiv
  obtain ⟨D,hd,hr,hdiv⟩ := hc.leading
    (h.select (i := 28) (d := 11) hl (by decide) (by decide) (by decide) hl')
    (by decide) t.ap t.bp (t.first.inward_power 3) (t.second.inward_power 2) hz rfl
    (by decide) (by rw [t.first.initial_power,natDegree_pow,form.da])
  rw [hz',t.first.initial_power,t.second.initial_power] at hdiv
  exact amplitude_zero form.da hd (hr.trans (zero_mul _)) hdiv

end J2.Eleven375
