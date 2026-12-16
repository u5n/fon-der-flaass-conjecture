import FonDerFlaassV2.ShiftedPositive
import FonDerFlaassV2.ShiftedCheck
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

theorem integer_gap_nonneg (d : ℤ) : 0≤d*(d-1) := by
  by_cases h : 1≤d
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem deficit_tangent (G : V → V → Prop) (S : Finset V) (L l : ℤ) :
    l*(2*((S.card : ℤ)*L-arcs G S)-(S.card : ℤ)*(l+1))≤deficit G S L := by
  have h : 0≤∑ u∈S, (L-deg G S u-l)*(L-deg G S u-l-1) :=
    sum_nonneg fun u _ => integer_gap_nonneg _
  have he : (∑ u∈S, (L-deg G S u-l)*(L-deg G S u-l-1)) =
      deficit G S L-l*(2*((S.card : ℤ)*L-arcs G S)-(S.card : ℤ)*(l+1)) := by
    calc
      _ = ∑ u∈S, ((L-deg G S u)*(L-deg G S u-1)-2*l*(L-deg G S u)+l*(l+1)) :=
        sum_congr rfl fun u _ => by ring
      _ = _ := by
        unfold deficit arcs
        simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
        ring
  rw [he] at h
  omega

theorem deficit_cauchy (G : V → V → Prop) (S : Finset V) (L : ℤ) :
    ((S.card : ℤ)*L-arcs G S)^2≤
      (S.card : ℤ)*(deficit G S L+((S.card : ℤ)*L-arcs G S)) := by
  let f := fun u => L-deg G S u
  have hp : 0≤∑ u∈S,∑ v∈S,(f u-f v)^2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => sq_nonneg _
  have hsum : (∑ u∈S,f u)=(S.card : ℤ)*L-arcs G S := by
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,arcs]
  have hsq : (∑ u∈S,f u^2)=deficit G S L+((S.card : ℤ)*L-arcs G S) := by
    rw [←hsum]
    unfold deficit
    rw [←sum_add_distrib]
    exact sum_congr rfl fun u _ => by dsimp [f]; ring
  have he : (∑ u∈S,∑ v∈S,(f u-f v)^2)=
      2*((S.card : ℤ)*(∑ u∈S,f u^2))-2*(∑ u∈S,f u)^2 := by
    calc
      _ = ∑ u∈S,∑ v∈S,(f u^2+f v^2-2*(f u*f v)) :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]
        ring
  rw [he,hsum,hsq] at hp
  omega

theorem oriented_arcs_bound {G : V → V → Prop} (ho : oriented G) (S : Finset V) :
    2*arcs G S≤(S.card : ℤ)*((S.card : ℤ)-1) := by
  have h := sum_le_sum (s:=S) fun u hu => irreflexive_deg_bound (adj_symm0 ho).1 S u hu
  simp only [sum_const,nsmul_eq_mul] at h
  change arcs (adj G) S≤_ at h
  rwa [core_adj_arcs ho S] at h

theorem shifted_deficit_chain {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (r s c α β : ℤ) (ha : (A.card : ℤ)=r-s+c+α) (hb : (B.card : ℤ)=r-s+c+β)
    (hC : (C.card : ℤ)=c) (hr : α+β=r+s) :
    0≤qsum G (A∪B) r ∧ qsum G (A∪B) r≤deficit G (A∪B∪C) (r+c) ∧
    2*(r*(3*r-s)-(r-s+α)*(r-s+β)-err G A B)+c*(2*s+1-c)+4*miss G A B≤
      2*((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C)) ∧
    3*r^2+2*r*s-s^2+4*c*s-2*c^2+2*c-4*err G A B≤
      4*((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C)) ∧
    ((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C))^2≤
      (3*r-s+3*c)*(deficit G (A∪B∪C) (r+c)+
        ((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C))) := by
  have hAB : ((A∪B).card : ℤ)=3*r-s+2*c := by
    rw [card_union_of_disjoint hd,Nat.cast_add,ha,hb]
    omega
  have hTot : ((A∪B∪C).card : ℤ)=3*r-s+3*c := by
    rw [card_union_of_disjoint hc,Nat.cast_add,hAB,hC]
    ring
  have hstrong : 2*(r*(3*r-s)-(r-s+α)*(r-s+β)-err G A B)+
      c*(2*s+1-c)+4*miss G A B≤2*((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C)) := by
    have hcAr := oriented_arcs_bound ho C
    rw [hC] at hcAr
    have habAr := arcs_union ho A B hd
    have hallAr := arcs_union ho (A∪B) C hc
    have hm := links_missing G A B
    rw [ha,hb] at hm
    have hmCross := links_missing G (A∪B) C
    have hm0 := miss_nonneg G (A∪B) C
    rw [hAB,hC] at hmCross
    have hcSum : c*(α+β)=c*(r+s) := by rw [hr]
    unfold err
    nlinarith only [hcAr,habAr,hallAr,hm,hmCross,hm0,hcSum]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (le_max_left ..),?_,hstrong,?_,?_⟩
  · unfold deficit qsum
    rw [sum_union hc]
    have h1 : (∑ u∈A∪B,cost r (deg G (A∪B) u))≤
        ∑ u∈A∪B,(r+c-deg G (A∪B∪C) u)*(r+c-deg G (A∪B∪C) u-1) := by
      apply sum_le_sum
      intro u _
      have hde : deg G (A∪B∪C) u=deg G (A∪B) u+deg G C u := by
        unfold deg
        exact sum_union hc
      have hh := coord_deg_le G C u
      have hh' : r-deg G (A∪B) u≤r+c-deg G (A∪B∪C) u := by omega
      unfold cost
      by_cases h : 1≤r-deg G (A∪B) u
      · rw [max_eq_right (by omega),max_eq_right (by omega)]
        exact mul_le_mul hh' (by omega) (by omega) (by omega)
      · rw [max_eq_left (by omega : r-1-deg G (A∪B) u≤0),mul_zero]
        exact integer_gap_nonneg _
    refine h1.trans (le_add_of_nonneg_right ?_)
    exact sum_nonneg fun u _ => integer_gap_nonneg _
  · have hsq : (α+β)^2=(r+s)^2 := by rw [hr]
    have hprod : (r-s)*(α+β)=(r-s)*(r+s) := by rw [hr]
    have hm := miss_nonneg G A B
    nlinarith only [hstrong,hsq,hprod,hm,sq_nonneg (α-β)]
  · have hh := deficit_cauchy G (A∪B∪C) (r+c)
    rwa [hTot] at hh

theorem shifted_directed (V : Type) : coordDirected V := by
  intro G A B r ho hc hd hr ha hb
  exact qsum_clone_bounds A B r ho hc hd hr ha hb
    (fun R hor hcl hzero => qsum_ferrers R A B r hor hcl hd hr ha hb hzero)

theorem three_mul_base (r : ℤ) : 3*ShiftedFinite.base r=r*(r-1)*(2*r-1) := by
  have hd : (3 : ℤ)∣r*(r-1)*(2*r-1) := by
    have hm : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
    rcases hm with hm | hm | hm
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hm) (r-1)) (2*r-1)
    · have hh : (r-1)%3=0 := by omega
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hh) r) (2*r-1)
    · have hh : (2*r-1)%3=0 := by omega
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hh) (r*(r-1))
  exact Int.mul_ediv_cancel' hd

theorem shifted_Qmin {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (r s c α β PA PB : ℤ) (hr2 : 2≤r)
    (ha : (A.card : ℤ)=r-s+c+α) (hb : (B.card : ℤ)=r-s+c+β)
    (hC : (C.card : ℤ)=c) (hr : α+β=r+s)
    (hra : r≤(A.card : ℤ)) (hrb : r≤(B.card : ℤ))
    (hPA : phi2 (adj G) A≤2*PA) (hPB : phi2 (adj G) B≤2*PB) :
    r*(r-1)*(2*r-1)-6*(r-1)*err G A B-
      3*(3*r-s-2+2*c)*min (arcs G A) (arcs G B)≤3*deficit G (A∪B∪C) (r+c) ∧
    ShiftedFinite.base r-2*(r-1)*err G A B-
      min ((r-s+c+β-2)*arcs G A+PA) ((r-s+c+α-2)*arcs G B+PB)≤
        deficit G (A∪B∪C) (r+c) := by
  obtain ⟨_,hQD,_,_,_⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hr
  obtain ⟨hqB,hQB⟩ := shifted_directed V G A B r ho hclean hd hr2 hra hrb
  obtain ⟨hqA,hQA⟩ := shifted_directed V G B A r ho hclean hd.symm hr2 hrb hra
  rw [union_comm B A,coord_err_swap G B A] at hqA hQA
  have hsize : (A.card : ℤ)+B.card-2=3*r-s-2+2*c := by omega
  have hsize' : (B.card : ℤ)+A.card-2=3*r-s-2+2*c := by omega
  rw [hsize] at hqB
  rw [hsize'] at hqA
  rw [hb] at hQA
  rw [ha] at hQB
  constructor
  · rcases le_total (arcs G A) (arcs G B) with hle | hle
    · rw [min_eq_left hle]
      linarith only [hqA,hQD]
    · rw [min_eq_right hle]
      linarith only [hqB,hQD]
  · have hbase := three_mul_base r
    rcases le_total ((r-s+c+β-2)*arcs G A+PA)
      ((r-s+c+α-2)*arcs G B+PB) with hle | hle
    · rw [min_eq_left hle]
      nlinarith only [hQA,hQD,hPA,hbase]
    · rw [min_eq_right hle]
      nlinarith only [hQB,hQD,hPB,hbase]

end FonDerFlaassV2
