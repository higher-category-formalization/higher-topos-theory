module

public import HigherToposTheory.Chapter4.SmoothMaps
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter3.MappingRightFibration
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
public import LeanFormalizations.Quasicategories.SectionSpaceLimits
import all LeanFormalizations.Quasicategories.SectionSpaceLimits

/-!
# Sections of dependent right fibrations along a smooth map

Taking the dependent product of a right fibration along a smooth map
yields a right fibration. Its sections are the actual sections on the
pullback, with the same simplicial parameters and restriction maps.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E S : SSet.{u}} (p : E ⟶ S)

/-- The dependent product functor for the original slice pullback. -/
abbrev dependentProduct : Over E ⥤ Over S :=
  @Functor.rightAdjoint _ _ _ _ (Over.pullback p) (simplicialSlicePullback_isLeftAdjoint p)

/-- The dependent product is right adjoint to the original slice pullback. -/
abbrev dependentProductAdjunction : Over.pullback p ⊣ dependentProduct p :=
  letI := simplicialSlicePullback_isLeftAdjoint p
  Adjunction.ofIsLeftAdjoint (Over.pullback p)

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness is the lifting condition needed for the dependent product to
carry right fibrations to right fibrations. -/
theorem rightFibrations_dependentProduct_of_smooth (hp : IsSmooth p) {Z : Over E}
    (hZ : rightFibrations Z.hom) :
    rightFibrations ((dependentProduct p).obj Z).hom := by
  let F := Over.pullback p
  let a := dependentProductAdjunction p
  let Z' := (dependentProduct p).obj Z
  intro K L j hj
  refine ⟨fun {u b} sq ↦ ?_⟩
  let i : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
  let s : Over.mk (j ≫ b) ⟶ Z' := Over.homMk u sq.w
  let h := (a.homEquiv _ Z).symm s
  have hj' : rightAnodyneExtensions (F.map i).left :=
    (isSmooth_iff_smoothMaps _).1 hp i (rightHornInclusions.le_llp_rlp j hj)
  let w : CommSq h.left (F.map i).left Z.hom (F.obj (Over.mk b)).hom :=
    ⟨h.w.trans (F.map i).w.symm⟩
  obtain ⟨l⟩ := ((hj' _ hZ).sq_hasLift w).exists_lift
  let k : F.obj (Over.mk b) ⟶ Z := Over.homMk l.l l.fac_right
  let s' := a.homEquiv _ Z k
  have hs : i ≫ s' = s := by
    have hh : F.map i ≫ k = h := Over.OverMorphism.ext l.fac_left
    exact (a.homEquiv_naturality_left i k).symm.trans
      ((congrArg (a.homEquiv _ Z) hh).trans (Equiv.apply_symm_apply _ _))
  exact CommSq.HasLift.mk' ⟨s'.left, congrArg Over.Hom.left hs, s'.w⟩

private def parameterSliceIso {A : SSet.{u}} (a : A ⟶ S) (T : SSet.{u}) :
    parameterProbe (pullback.snd a p) T ≅ (Over.pullback p).obj (parameterProbe a T) :=
  Over.isoMk (parameterPullbackIso a p T).symm (parameterPullbackInv_snd a p T)

private def dependentSectionHomEquiv {A : SSet.{u}} (a : A ⟶ S) (Z : Over E) (T : SSet.{u}) :
    (T ⟶ sectionSpace ((dependentProduct p).obj Z).hom a) ≃
      (T ⟶ sectionSpace Z.hom (pullback.snd a p)) :=
  (sectionProbeEquiv a _ T).trans (((dependentProductAdjunction p).homEquiv _ Z).symm.trans
    (((parameterSliceIso p a T).symm.homCongr (Iso.refl Z)).trans
      (sectionProbeEquiv (pullback.snd a p) Z T).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem sectionProbeEquiv_map_naturality {S : SSet.{u}} {U V : Over S}
    {K L : SSet.{u}} (Z : Over S) (i : U ⟶ V) (k : K ⟶ L)
    (f : L ⟶ sectionSpace Z.hom V.hom) :
    sectionProbeEquiv U.hom Z K (k ≫ f ≫ (sectionSpaceFunctor Z.hom).map i.op) =
      parameterProbeMap i.left i.w k ≫ sectionProbeEquiv V.hom Z L f := by
  apply Over.OverMorphism.ext
  change (sectionSpaceHomEquiv Z.hom U.hom K
    (k ≫ f ≫ (sectionSpaceFunctor Z.hom).map i.op)).val =
    (i.left ⊗ₘ k) ≫ (sectionSpaceHomEquiv Z.hom V.hom L f).val
  rw [← Category.assoc, sectionSpaceHomEquiv_comp_map, sectionSpaceHomEquiv_comp_parameter,
    ← Category.assoc, tensorHom_def]

set_option backward.isDefEq.respectTransparency false in
private theorem dependentSectionHomEquiv_naturality {A B T U : SSet.{u}}
    {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a)
    (Z : Over E) (k : T ⟶ U)
    (f : U ⟶ sectionSpace ((dependentProduct p).obj Z).hom b) :
    dependentSectionHomEquiv p a Z T
      (k ≫ f ≫ (sectionSpaceFunctor ((dependentProduct p).obj Z).hom).map
        (Over.homMk i hi : Over.mk a ⟶ Over.mk b).op) =
      k ≫ dependentSectionHomEquiv p b Z U f ≫
        (sectionSpaceFunctor Z.hom).map
          ((Over.pullback p).map (Over.homMk i hi : Over.mk a ⟶ Over.mk b)).op := by
  let R := (dependentProduct p).obj Z
  let F := Over.pullback p
  let I : Over.mk a ⟶ Over.mk b := Over.homMk i hi
  let H := (dependentProductAdjunction p).homEquiv (parameterProbe b U) Z
  let g := H.symm (sectionProbeEquiv b R U f)
  apply (sectionProbeEquiv (pullback.snd a p) Z T).injective
  have hhL : (sectionProbeEquiv a R T) (k ≫ f ≫ (sectionSpaceFunctor R.hom).map I.op) =
      parameterProbeMap i hi k ≫ sectionProbeEquiv b R U f := sectionProbeEquiv_map_naturality R I k f
  have hhR := sectionProbeEquiv_map_naturality Z (F.map I) k (dependentSectionHomEquiv p b Z U f)
  change (sectionProbeEquiv (pullback.snd a p) Z T) (k ≫ dependentSectionHomEquiv p b Z U f ≫
      (sectionSpaceFunctor Z.hom).map (F.map I).op) = _ at hhR
  change (sectionProbeEquiv (pullback.snd a p) Z T) (dependentSectionHomEquiv p a Z T
      (k ≫ f ≫ (sectionSpaceFunctor R.hom).map I.op)) =
    (sectionProbeEquiv (pullback.snd a p) Z T) (k ≫ dependentSectionHomEquiv p b Z U f ≫
      (sectionSpaceFunctor Z.hom).map (F.map I).op)
  conv_lhs =>
    simp only [dependentSectionHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
      Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  rw [hhL, Adjunction.homEquiv_naturality_left_symm, hhR]
  have hEq : sectionProbeEquiv (pullback.snd b p) Z U (dependentSectionHomEquiv p b Z U f) =
      (parameterSliceIso p b U).hom ≫ g := by
    simp only [dependentSectionHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
      Iso.symm_inv, Iso.refl_hom, Category.comp_id, g, H]
    rfl
  change (sectionProbeEquiv (F.obj (Over.mk b)).hom Z U) (dependentSectionHomEquiv p b Z U f) =
      (parameterSliceIso p b U).hom ≫ g at hEq
  rw [hEq, ← Category.assoc, ← Category.assoc]
  congr 1
  exact Over.OverMorphism.ext (parameterPullbackIso_naturality p i hi k)


set_option backward.isDefEq.respectTransparency false in
private theorem dependentSectionHomEquiv_parameter {A T U : SSet.{u}} (a : A ⟶ S)
    (Z : Over E) (k : T ⟶ U) (f : U ⟶ sectionSpace ((dependentProduct p).obj Z).hom a) :
    dependentSectionHomEquiv p a Z T (k ≫ f) = k ≫ dependentSectionHomEquiv p a Z U f := by
  have he : (Over.homMk (𝟙 A) (Category.id_comp a) : Over.mk a ⟶ Over.mk a) = 𝟙 _ :=
    Over.OverMorphism.ext rfl
  have h := dependentSectionHomEquiv_naturality p (𝟙 A) (Category.id_comp a) Z k f
  simp only [he, op_id, CategoryTheory.Functor.map_id] at h
  change dependentSectionHomEquiv p a Z T (k ≫ f ≫ 𝟙 (sectionSpace _ a)) =
    k ≫ dependentSectionHomEquiv p a Z U f ≫ 𝟙 (sectionSpace Z.hom (pullback.snd a p)) at h
  simpa only [Category.comp_id] using h

/-- Sections of the dependent product over a simplicial diagram are sections of
the original right fibration over the actual pullback of that diagram. -/
def dependentSectionIso {A : SSet.{u}} (a : A ⟶ S) (Z : Over E) :
    sectionSpace ((dependentProduct p).obj Z).hom a ≅ sectionSpace Z.hom (pullback.snd a p) :=
  simplicialIsoOfHomEquiv (dependentSectionHomEquiv p a Z) (dependentSectionHomEquiv_parameter p a Z)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem dependentSectionIso_naturality {A B : SSet.{u}} {a : A ⟶ S} {b : B ⟶ S}
    (i : A ⟶ B) (hi : i ≫ b = a) (Z : Over E) :
    (sectionSpaceFunctor ((dependentProduct p).obj Z).hom).map
      (Over.homMk i hi : Over.mk a ⟶ Over.mk b).op ≫ (dependentSectionIso p a Z).hom =
    (dependentSectionIso p b Z).hom ≫ (sectionSpaceFunctor Z.hom).map
      ((Over.pullback p).map (Over.homMk i hi : Over.mk a ⟶ Over.mk b)).op := by
  let R := (dependentProduct p).obj Z
  let j : sectionSpace R.hom b ⟶ sectionSpace R.hom a :=
    (sectionSpaceFunctor R.hom).map (Over.homMk i hi : Over.mk a ⟶ Over.mk b).op
  have hh := dependentSectionHomEquiv_naturality p i hi Z (𝟙 (sectionSpace R.hom b)) (𝟙 _)
  change j ≫ dependentSectionHomEquiv p a Z _ (𝟙 _) =
    dependentSectionHomEquiv p b Z _ (𝟙 _) ≫ _
  exact (dependentSectionHomEquiv_parameter p a Z j (𝟙 _)).symm.trans
    (by simpa only [Category.id_comp, Category.comp_id] using hh)


variable {X Y : SSet.{u}} (b : X ⟶ Y)

private def baseChangeSectionHomEquiv {A : SSet.{u}} (a : A ⟶ X) (Z : Over Y) (T : SSet.{u}) :
    (T ⟶ sectionSpace ((Over.pullback b).obj Z).hom a) ≃ (T ⟶ sectionSpace Z.hom (a ≫ b)) :=
  (sectionProbeEquiv a _ T).trans (((Over.mapPullbackAdj b).homEquiv _ Z).symm.trans
    (sectionProbeEquiv (a ≫ b) Z T).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSectionHomEquiv_naturality {A B T U : SSet.{u}}
    {a : A ⟶ X} {c : B ⟶ X} (i : A ⟶ B) (hi : i ≫ c = a) (Z : Over Y) (k : T ⟶ U)
    (f : U ⟶ sectionSpace ((Over.pullback b).obj Z).hom c) :
    baseChangeSectionHomEquiv b a Z T
      (k ≫ f ≫ (sectionSpaceFunctor ((Over.pullback b).obj Z).hom).map
        (Over.homMk i hi : Over.mk a ⟶ Over.mk c).op) =
      k ≫ baseChangeSectionHomEquiv b c Z U f ≫ (sectionSpaceFunctor Z.hom).map
        ((Over.map b).map (Over.homMk i hi : Over.mk a ⟶ Over.mk c)).op := by
  let R := (Over.pullback b).obj Z
  let G := Over.map b
  let I : Over.mk a ⟶ Over.mk c := Over.homMk i hi
  let g := ((Over.mapPullbackAdj b).homEquiv _ Z).symm (sectionProbeEquiv c R U f)
  apply (sectionProbeEquiv (a ≫ b) Z T).injective
  have hl := sectionProbeEquiv_map_naturality R I k f
  change sectionProbeEquiv a R T (k ≫ f ≫ (sectionSpaceFunctor R.hom).map I.op) =
    parameterProbeMap i hi k ≫ sectionProbeEquiv c R U f at hl
  have hr := sectionProbeEquiv_map_naturality Z (G.map I) k (baseChangeSectionHomEquiv b c Z U f)
  change sectionProbeEquiv (a ≫ b) Z T (k ≫ baseChangeSectionHomEquiv b c Z U f ≫
    (sectionSpaceFunctor Z.hom).map (G.map I).op) = _ at hr
  have he : sectionProbeEquiv (G.obj (Over.mk c)).hom Z U (baseChangeSectionHomEquiv b c Z U f) = g :=
    Equiv.apply_symm_apply _ _
  change sectionProbeEquiv (a ≫ b) Z T
      (baseChangeSectionHomEquiv b a Z T (k ≫ f ≫ (sectionSpaceFunctor R.hom).map I.op)) =
    sectionProbeEquiv (a ≫ b) Z T (k ≫ baseChangeSectionHomEquiv b c Z U f ≫
      (sectionSpaceFunctor Z.hom).map (G.map I).op)
  conv_lhs => simp only [baseChangeSectionHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hl, Adjunction.homEquiv_naturality_left_symm, hr, he]
  exact (sectionProbeEquiv (a ≫ b) Z T).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSectionHomEquiv_parameter {A T U : SSet.{u}} (a : A ⟶ X) (Z : Over Y)
    (k : T ⟶ U) (f : U ⟶ sectionSpace ((Over.pullback b).obj Z).hom a) :
    baseChangeSectionHomEquiv b a Z T (k ≫ f) = k ≫ baseChangeSectionHomEquiv b a Z U f := by
  have he : (Over.homMk (𝟙 A) (Category.id_comp a) : Over.mk a ⟶ Over.mk a) = 𝟙 _ :=
    Over.OverMorphism.ext rfl
  have h := baseChangeSectionHomEquiv_naturality b (𝟙 A) (Category.id_comp a) Z k f
  simp only [he, op_id, CategoryTheory.Functor.map_id] at h
  change baseChangeSectionHomEquiv b a Z T (k ≫ f ≫ 𝟙 (sectionSpace _ a)) =
    k ≫ baseChangeSectionHomEquiv b a Z U f ≫ 𝟙 (sectionSpace Z.hom (a ≫ b)) at h
  simpa only [Category.comp_id] using h

/-- Sections of the actual pullback over a probe are identified with sections
over the composite probe. -/
def baseChangeSectionIso {A : SSet.{u}} (a : A ⟶ X) (Z : Over Y) :
    sectionSpace ((Over.pullback b).obj Z).hom a ≅ sectionSpace Z.hom (a ≫ b) :=
  simplicialIsoOfHomEquiv (baseChangeSectionHomEquiv b a Z) (baseChangeSectionHomEquiv_parameter b a Z)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem baseChangeSectionIso_naturality {A B : SSet.{u}} {a : A ⟶ X} {c : B ⟶ X}
    (i : A ⟶ B) (hi : i ≫ c = a) (Z : Over Y) :
    (sectionSpaceFunctor ((Over.pullback b).obj Z).hom).map
      (Over.homMk i hi : Over.mk a ⟶ Over.mk c).op ≫ (baseChangeSectionIso b a Z).hom =
    (baseChangeSectionIso b c Z).hom ≫ (sectionSpaceFunctor Z.hom).map
      ((Over.map b).map (Over.homMk i hi : Over.mk a ⟶ Over.mk c)).op := by
  let R := (Over.pullback b).obj Z
  let j : sectionSpace R.hom c ⟶ sectionSpace R.hom a :=
    (sectionSpaceFunctor R.hom).map (Over.homMk i hi : Over.mk a ⟶ Over.mk c).op
  have hh := baseChangeSectionHomEquiv_naturality b i hi Z (𝟙 (sectionSpace R.hom c)) (𝟙 _)
  change j ≫ baseChangeSectionHomEquiv b a Z _ (𝟙 _) =
    baseChangeSectionHomEquiv b c Z _ (𝟙 _) ≫ _
  exact (baseChangeSectionHomEquiv_parameter b a Z j (𝟙 _)).symm.trans
    (by simpa only [Category.id_comp, Category.comp_id] using hh)


private theorem geometricWeakEquivalence_iff_of_square {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : C ⟶ D} {i : A ⟶ C} {j : B ⟶ D} (h : f ≫ j = i ≫ g)
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j) :
    simplicialGeometricWeakEquivalences f ↔ simplicialGeometricWeakEquivalences g := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  calc
    W f ↔ W (f ≫ j) := (W.postcomp_iff _ _ hj).symm
    _ ↔ W (i ≫ g) := by rw [h]
    _ ↔ W g := W.precomp_iff _ _ hi

set_option backward.isDefEq.respectTransparency false in
/-- A section equivalence into the dependent product transports the section
restriction test to the actual pulled-back probes. -/
theorem geometric_sectionRestriction_iff_dependentProduct {X Y : Over S}
    (Z : Over E) (U : Over S) (m : U ⟶ (dependentProduct p).obj Z)
    (hm : RightFibrationSectionEquivalence m) (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor U.hom).map f.op) ↔
      simplicialGeometricWeakEquivalences ((sectionSpaceFunctor Z.hom).map ((Over.pullback p).map f).op) := by
  obtain ⟨A, a, rfl⟩ := Over.mk_surjective X
  obtain ⟨B, b, rfl⟩ := Over.mk_surjective Y
  let V := (dependentProduct p).obj Z
  let G := sectionSpaceFunctor U.hom
  let H := sectionSpaceFunctor V.hom
  let J := sectionSpaceFunctor Z.hom
  let ξ := sectionSpacePostcomposeNatTrans U.hom V.hom m.left m.w
  have hX : simplicialGeometricWeakEquivalences (ξ.app (Opposite.op (Over.mk a))) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (hm (Over.mk a)).2.2
  have hY : simplicialGeometricWeakEquivalences (ξ.app (Opposite.op (Over.mk b))) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (hm (Over.mk b)).2.2
  have h₁ : simplicialGeometricWeakEquivalences (G.map f.op) ↔
      simplicialGeometricWeakEquivalences (H.map f.op) :=
    geometricWeakEquivalence_iff_of_square (ξ.naturality f.op) hY hX
  have he : (Over.homMk f.left f.w : Over.mk a ⟶ Over.mk b) = f := Over.OverMorphism.ext rfl
  have h₂ : H.map f.op ≫ (dependentSectionIso p a Z).hom =
      (dependentSectionIso p b Z).hom ≫ J.map ((Over.pullback p).map f).op := by
    have hh := dependentSectionIso_naturality p f.left f.w Z
    rw [he] at hh
    exact hh
  exact h₁.trans (geometricWeakEquivalence_iff_of_square h₂
    (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
/-- Base change identifies the geometric section restriction tests. -/
theorem geometric_sectionRestriction_iff_baseChange {A B : Over X} (f : A ⟶ B) (Z : Over Y) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor ((Over.pullback b).obj Z).hom).map f.op) ↔
      simplicialGeometricWeakEquivalences ((sectionSpaceFunctor Z.hom).map ((Over.map b).map f).op) := by
  obtain ⟨P, a, rfl⟩ := Over.mk_surjective A
  obtain ⟨Q, c, rfl⟩ := Over.mk_surjective B
  have he : (Over.homMk f.left f.w : Over.mk a ⟶ Over.mk c) = f := Over.OverMorphism.ext rfl
  have h₂ : (sectionSpaceFunctor ((Over.pullback b).obj Z).hom).map f.op ≫
        (baseChangeSectionIso b a Z).hom =
      (baseChangeSectionIso b c Z).hom ≫ (sectionSpaceFunctor Z.hom).map ((Over.map b).map f).op := by
    have hh := baseChangeSectionIso_naturality b f.left f.w Z
    rw [he] at hh
    exact hh
  exact geometricWeakEquivalence_iff_of_square h₂
    (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _)


set_option backward.isDefEq.respectTransparency false in
private theorem dependentSectionIso_adjunctSections {A M : SSet.{u}} (a : A ⟶ S)
    {U : Over S} {Z : Over E} (l : (Over.pullback p).obj U ⟶ Z)
    (k : M ⟶ sectionSpace U.hom a) :
    let m := (dependentProductAdjunction p).homEquiv U Z l
    let V := (dependentProduct p).obj Z
    let t := sectionSpacePostcompose U.hom V.hom m.left m.w a
    (sectionProbeEquiv (pullback.snd a p) Z M) (k ≫ t ≫ (dependentSectionIso p a Z).hom) =
      (parameterSliceIso p a M).hom ≫ (Over.pullback p).map (sectionProbeEquiv a U M k) ≫ l := by
  intro m V t
  let w := k ≫ t
  have he : sectionProbeEquiv a V M w = sectionProbeEquiv a U M k ≫ m := by
    apply Over.OverMorphism.ext
    change (sectionSpaceHomEquiv V.hom a M (k ≫ t)).val =
      (sectionSpaceHomEquiv U.hom a M k).val ≫ m.left
    exact sectionSpaceHomEquiv_comp_postcompose U.hom V.hom m.left m.w a k
  have htop := dependentSectionHomEquiv_parameter p a Z w (𝟙 _)
  rw [Category.comp_id] at htop
  change dependentSectionHomEquiv p a Z M w = w ≫ (dependentSectionIso p a Z).hom at htop
  rw [← Category.assoc, ← htop]
  simp only [dependentSectionHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
    Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  change (parameterSliceIso p a M).hom ≫
      ((dependentProductAdjunction p).homEquiv (parameterProbe a M) Z).symm
        ((sectionProbeEquiv a V M) w) = _
  rw [he, Adjunction.homEquiv_naturality_left_symm]
  have hh : ((dependentProductAdjunction p).homEquiv U Z).symm m = l :=
    Equiv.symm_apply_apply _ _
  rw [hh]


set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSectionIso_probe {A M : SSet.{u}} (a : A ⟶ X) (Z : Over Y)
    (k : M ⟶ sectionSpace ((Over.pullback b).obj Z).hom a) :
    (sectionSpaceHomEquiv Z.hom (a ≫ b) M (k ≫ (baseChangeSectionIso b a Z).hom)).val =
      (sectionSpaceHomEquiv ((Over.pullback b).obj Z).hom a M k).val ≫ pullback.fst Z.hom b := by
  have he := baseChangeSectionHomEquiv_parameter b a Z k (𝟙 _)
  rw [Category.comp_id] at he
  change baseChangeSectionHomEquiv b a Z M k = k ≫ (baseChangeSectionIso b a Z).hom at he
  rw [← he]
  change (sectionProbeEquiv (a ≫ b) Z M
      (baseChangeSectionHomEquiv b a Z M k)).left = _
  simp only [baseChangeSectionHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_counit,
    Over.mapPullbackAdj_counit_app]
  exact congrArg Over.Hom.left ((sectionProbeEquiv (a ≫ b) Z M).apply_symm_apply _)


set_option backward.isDefEq.respectTransparency false in
/-- The pointwise equivalence of right fibrations follows from the geometric
comparison of section spaces over each standard point. -/
theorem rightFibrationPointwiseEquivalence_of_vertexSectionComparisons
    {U V : Over S} (f : U ⟶ V) (hu : rightFibrations U.hom) (hv : rightFibrations V.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, simplicialGeometricWeakEquivalences
      (sectionSpacePostcompose U.hom V.hom f.left f.w v)) :
    RightFibrationPointwiseEquivalence f := by
  intro v
  let A := pointSectionSpaceIso U.hom v
  let B := pointSectionSpaceIso V.hom v
  let r := vertexFiberMap U.hom V.hom f.left f.w v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback U.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hu _
  let : (pullback V.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hv _
  have he : sectionSpacePostcompose U.hom V.hom f.left f.w v ≫ B.hom = A.hom ≫ r :=
    pointSectionSpaceIso_naturality f v
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan r).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r).1
      ((geometricWeakEquivalence_iff_of_square he (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.of_isIso _)).1 (h v)))


private abbrev probeSectionInPullback {A K M : SSet.{u}} (a : A ⟶ S) (d : K ⟶ pullback a p)
    (U : Over S) (h : M ⟶ sectionSpace U.hom a) :
    K ⊗ M ⟶ ((Over.pullback p).obj U).left :=
  (d ▷ M) ≫ (parameterSliceIso p a M).hom.left ≫ ((Over.pullback p).map (sectionProbeEquiv a U M h)).left

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem probeSectionInPullback_base {A K M : SSet.{u}} (a : A ⟶ S) (d : K ⟶ pullback a p)
    (U : Over S) (h : M ⟶ sectionSpace U.hom a) :
    probeSectionInPullback p a d U h ≫ ((Over.pullback p).obj U).hom =
      fst K M ≫ d ≫ pullback.snd a p := by
  rw [probeSectionInPullback, Category.assoc, Category.assoc, Over.w, Over.w]
  exact CartesianMonoidalCategory.whiskerRight_fst_assoc d M _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem probeSectionInPullback_section {A K M : SSet.{u}} (a : A ⟶ S) (d : K ⟶ pullback a p)
    (U : Over S) (h : M ⟶ sectionSpace U.hom a) :
    probeSectionInPullback p a d U h ≫ pullback.fst U.hom p =
      ((d ≫ pullback.fst a p) ▷ M) ≫ (sectionSpaceHomEquiv U.hom a M h).val := by
  let f := sectionProbeEquiv a U M h
  have hf : ((Over.pullback p).map f).left ≫ pullback.fst U.hom p =
      pullback.fst (parameterProbe a M).hom p ≫ f.left := pullback.lift_fst _ _ _
  change ((d ▷ M) ≫ (parameterPullbackIso a p M).inv ≫ ((Over.pullback p).map f).left) ≫ _ = _
  rw [Category.assoc, Category.assoc, hf]
  change (d ▷ M) ≫ parameterPullbackInv a p M ≫ pullback.fst _ p ≫ f.left = _
  rw [parameterPullbackInv_fst_assoc]
  change (d ▷ M) ≫ lift (fst _ _ ≫ pullback.fst a p) (snd _ _) ≫ f.left =
      ((d ≫ pullback.fst a p) ▷ M) ≫ f.left
  rw [← Category.assoc, comp_whiskerRight]
  apply congrArg (· ≫ f.left)
  apply CartesianMonoidalCategory.hom_ext <;> simp

end
end HigherToposTheory
