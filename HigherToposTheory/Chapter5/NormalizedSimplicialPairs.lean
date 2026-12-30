module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Normalized relative simplicial chains

The normalization of the relative chain complex of a simplicial pair is the
cokernel of the normalized map of its inclusion. Each degree has one
coefficient summand for each nondegenerate simplex outside the subobject.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

universe u v w

namespace SSetPair

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (P : SSetPair.{w}) (R : C)

abbrev normalizedIn :=
  SSet.normalizedChainComplexMap P.hom R

/-- The inclusion of the old nondegenerate simplices into the ambient ones. -/
def nonDegenerateIn (k : ℕ) : P.left.nonDegenerate k → P.right.nonDegenerate k :=
  fun x ↦ ⟨P.hom.app _ x.val, (SSet.nonDegenerate_iff_of_mono P.hom _).2 x.property⟩

theorem nonDegenerateIn_injective (k : ℕ) : Function.Injective (P.nonDegenerateIn k) := by
  intro x y h
  apply Subtype.ext
  have hm : Mono (P.hom.app (op ⦋k⦌)) := (NatTrans.mono_iff_mono_app P.hom).1 inferInstance _
  exact (mono_iff_injective _).1 hm (congrArg Subtype.val h)

/-- Nondegenerate simplices that are outside the old subobject. -/
abbrev NewSimplex (k : ℕ) := ((Set.range (P.nonDegenerateIn k))ᶜ : Set _)

theorem mem_range_nonDegenerateIn_iff {k : ℕ} (x : P.right.nonDegenerate k) :
    x ∈ Set.range (P.nonDegenerateIn k) ↔ x.val ∈ Set.range (P.hom.app (op ⦋k⦌)) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    have hnd : y ∈ P.left.nonDegenerate k :=
      (SSet.nonDegenerate_iff_of_mono P.hom y).1 (hy.symm ▸ x.property)
    exact ⟨⟨y, hnd⟩, Subtype.ext hy⟩

private abbrev sigmaIndexMap (k : ℕ) :=
  Sigma.map' (g := fun _ : P.left.nonDegenerate k ↦ R)
    (f := fun _ : P.right.nonDegenerate k ↦ R) (P.nonDegenerateIn k) (fun _ ↦ 𝟙 R)

private def normalizedXIso (A : SSet.{w}) (k : ℕ) :
    (A.normalizedChainComplex R).X k ≅ ∐ fun _ : A.nonDegenerate k ↦ R :=
  (A.isColimitCofanNormalizedChainComplex R k).coconePointUniqueUpToIso (coproductIsCoproduct _)

@[reassoc]
private theorem ι_normalizedXIso (A : SSet.{w}) (k : ℕ) (x : A.nonDegenerate k) :
    A.ιNormalizedChainComplex (R := R) x.val ≫ (normalizedXIso R A k).hom =
      Sigma.ι (fun _ : A.nonDegenerate k ↦ R) x :=
  (A.isColimitCofanNormalizedChainComplex R k).comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct _) ⟨x⟩

@[reassoc]
private theorem normalizedIn_f_iso (k : ℕ) :
    (P.normalizedIn R).f k ≫ (normalizedXIso R P.right k).hom =
      (normalizedXIso R P.left k).hom ≫
        sigmaIndexMap P R k := by
  apply SSet.normalizedChainComplex_hom_ext
  intro x hx
  rw [SSet.ι_normalizedChainComplexMap_f_assoc]
  change P.right.ιNormalizedChainComplex (P.nonDegenerateIn k ⟨x, hx⟩).val ≫
      (normalizedXIso R P.right k).hom = P.left.ιNormalizedChainComplex x ≫ _
  have hl : P.left.ιNormalizedChainComplex x ≫ (normalizedXIso R P.left k).hom =
      Sigma.ι (fun _ : P.left.nonDegenerate k ↦ R) ⟨x, hx⟩ :=
    ι_normalizedXIso R P.left k ⟨x, hx⟩
  rw [ι_normalizedXIso R _ k (P.nonDegenerateIn k ⟨x, hx⟩), ← Category.assoc, hl]
  simp only [sigmaIndexMap, Sigma.ι_comp_map', Category.id_comp]

instance : Mono (P.normalizedIn R) := by
  refine mono_of_mono_f _ fun k ↦ ?_
  have : Mono (sigmaIndexMap P R k) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ R) _ (P.nonDegenerateIn_injective k)
  exact mono_of_mono_fac (normalizedIn_f_iso P R k)

/-- The normalized relative chain complex. -/
abbrev normalizedRelative := cokernel (P.normalizedIn R)

abbrev normalizedRelativeπ := cokernel.π (P.normalizedIn R)

private def normalizedShortComplex : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (P.normalizedIn R) (P.normalizedRelativeπ R) (cokernel.condition _)

private theorem normalizedShortExact : (normalizedShortComplex P R).ShortExact := by
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
          mono_f := inferInstanceAs (Mono (P.normalizedIn R))
          epi_g := inferInstanceAs (Epi (P.normalizedRelativeπ R)) }

/-- The usual relative chain complex maps to its normalized quotient. -/
def toNormalizedRelative : P.chainComplex R ⟶ P.normalizedRelative R :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex R)
    (P.right.toNormalizedChainComplex R ≫ P.normalizedRelativeπ R) (by
      change SSet.chainComplexMap P.hom R ≫ P.right.toNormalizedChainComplex R ≫
        P.normalizedRelativeπ R = 0
      have h : P.left.toNormalizedChainComplex R ≫ P.normalizedIn R =
          SSet.chainComplexMap P.hom R ≫ P.right.toNormalizedChainComplex R :=
        SSet.toNormalizedChainComplex_normalizedChainComplexMap _ _
      rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero])).val

@[reassoc (attr := simp)]
theorem chainComplexπ_toNormalizedRelative :
    P.chainComplexπ R ≫ P.toNormalizedRelative R =
      P.right.toNormalizedChainComplex R ≫ P.normalizedRelativeπ R :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex R) _ _).property

instance : QuasiIso (P.toNormalizedRelative R) := by
  let m : P.chainComplexShortComplex R ⟶ normalizedShortComplex P R :=
    { τ₁ := P.left.toNormalizedChainComplex R
      τ₂ := P.right.toNormalizedChainComplex R
      τ₃ := P.toNormalizedRelative R
      comm₁₂ := SSet.toNormalizedChainComplex_normalizedChainComplexMap _ _
      comm₂₃ := (P.chainComplexπ_toNormalizedRelative R).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ m
    (P.shortExact_chainComplexShortComplex R) (normalizedShortExact P R)
    (inferInstanceAs (QuasiIso (P.left.toNormalizedChainComplex R)))
    (inferInstanceAs (QuasiIso (P.right.toNormalizedChainComplex R)))

variable {P} in
private theorem normalized_map_square {Q : SSetPair.{w}} (g : P ⟶ Q) :
    P.normalizedIn R ≫ SSet.normalizedChainComplexMap g.right R =
      SSet.normalizedChainComplexMap g.left R ≫ Q.normalizedIn R := by
  let F := SSet.normalizedChainComplexFunctorObj R
  change F.map P.hom ≫ F.map g.right = F.map g.left ≫ F.map Q.hom
  rw [← F.map_comp, ← F.map_comp, MorphismProperty.Arrow.w]

variable {P} in
/-- The map of normalized relative chains induced by a simplicial pair map. -/
def normalizedRelativeMap {Q : SSetPair.{w}} (g : P ⟶ Q) :
    P.normalizedRelative R ⟶ Q.normalizedRelative R :=
  cokernel.map _ _ (SSet.normalizedChainComplexMap g.left R)
    (SSet.normalizedChainComplexMap g.right R) (normalized_map_square R g)

variable {P} in
@[reassoc (attr := simp)]
theorem normalizedRelativeπ_map {Q : SSetPair.{w}} (g : P ⟶ Q) :
    P.normalizedRelativeπ R ≫ normalizedRelativeMap R g =
      SSet.normalizedChainComplexMap g.right R ≫ Q.normalizedRelativeπ R :=
  cokernel.π_desc _ _ _

variable {P} in
@[reassoc]
theorem toNormalizedRelative_naturality {Q : SSetPair.{w}} (g : P ⟶ Q) :
    P.toNormalizedRelative R ≫ normalizedRelativeMap R g =
      SSetPair.chainComplexMap g R ≫ Q.toNormalizedRelative R := by
  apply (cancel_epi (P.chainComplexπ R)).1
  rw [chainComplexπ_toNormalizedRelative_assoc, normalizedRelativeπ_map,
    SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc]
  have h : SSet.chainComplexMap g.right R ≫ Q.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap g R :=
    ((SSetPair.chainComplexFunctorπ C).app R).naturality g
  rw [← Category.assoc (P.chainComplexπ R), ← h, Category.assoc, chainComplexπ_toNormalizedRelative]

/-- The normalized relative group in one degree is the coproduct on the new
nondegenerate simplices. -/
def normalizedRelativeXIso (k : ℕ) :
    (P.normalizedRelative R).X k ≅ ∐ fun _ : P.NewSimplex k ↦ R :=
  PreservesCokernel.iso (eval _ _ k) (P.normalizedIn R) ≪≫
    cokernel.mapIso _ _ (normalizedXIso R P.left k) (normalizedXIso R P.right k)
      (normalizedIn_f_iso P R k) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (isColimitSigmaConstCokernelCofork R (P.nonDegenerateIn k))

/-- The summand map attached to a new nondegenerate simplex in the quotient. -/
def normalizedRelativeGenerator {k : ℕ} (x : P.NewSimplex k) :
    R ⟶ (P.normalizedRelative R).X k :=
  P.right.ιNormalizedChainComplex x.val.val ≫ (P.normalizedRelativeπ R).f k

@[reassoc]
theorem normalizedRelativeGenerator_XIso {k : ℕ} (x : P.NewSimplex k) :
    P.normalizedRelativeGenerator R x ≫ (P.normalizedRelativeXIso R k).hom =
      Sigma.ι (fun _ : P.NewSimplex k ↦ R) x := by
  let F := eval C (ComplexShape.down ℕ) k
  let i := P.normalizedIn R
  let e := PreservesCokernel.iso F i
  let j := sigmaIndexMap P R k
  let a := normalizedXIso R P.left k
  let b := normalizedXIso R P.right k
  let s := (cokernelIsCokernel j).coconePointUniqueUpToIso
    (isColimitSigmaConstCokernelCofork R (P.nonDegenerateIn k))
  have hsq : F.map i ≫ b.hom = a.hom ≫ j := normalizedIn_f_iso P R k
  have hπ : (P.normalizedRelativeπ R).f k ≫ e.hom = cokernel.π (F.map i) :=
    PreservesCokernel.π_iso_hom F i
  have hmap : cokernel.π (F.map i) ≫ (cokernel.mapIso _ _ a b hsq).hom = b.hom ≫ cokernel.π j :=
    cokernel.π_desc _ _ _
  have hSigma : cokernel.π j ≫ s.hom = (sigmaConstCokernelCofork R (P.nonDegenerateIn k)).π :=
    (cokernelIsCokernel j).comp_coconePointUniqueUpToIso_hom
      (isColimitSigmaConstCokernelCofork R (P.nonDegenerateIn k)) WalkingParallelPair.one
  simp only [normalizedRelativeGenerator, normalizedRelativeXIso, Iso.trans_hom, Category.assoc]
  change P.right.ιNormalizedChainComplex x.val.val ≫ (P.normalizedRelativeπ R).f k ≫
    e.hom ≫ (cokernel.mapIso _ _ a b hsq).hom ≫ s.hom = _
  rw [reassoc_of% hπ, reassoc_of% hmap]
  have hInc : P.right.ιNormalizedChainComplex x.val.val ≫ b.hom =
      Sigma.ι (fun _ : P.right.nonDegenerate k ↦ R) x.val := ι_normalizedXIso R _ k x.val
  rw [reassoc_of% hInc, hSigma]
  exact ι_sigmaConstCokernelCofork_π R _ x.val x.property

variable {P} in
@[reassoc]
theorem normalizedRelativeGenerator_map {Q : SSetPair.{w}} (g : P ⟶ Q)
    {k : ℕ} (x : P.NewSimplex k) (y : Q.NewSimplex k)
    (h : g.right.app _ x.val.val = y.val.val) :
    P.normalizedRelativeGenerator R x ≫ (normalizedRelativeMap R g).f k =
      Q.normalizedRelativeGenerator R y := by
  unfold normalizedRelativeGenerator
  rw [Category.assoc, ← HomologicalComplex.comp_f, normalizedRelativeπ_map,
    HomologicalComplex.comp_f, SSet.ι_normalizedChainComplexMap_f_assoc, h]

end

end SSetPair
