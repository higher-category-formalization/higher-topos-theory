module

public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.ContravariantSimplicialModel
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter4.CofinalContravariantEquivalence
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-!
# Colimit cones and contravariant equivalences

[HTT Lemma 5.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=343)
gives invariance of limits and, dually, of colimits under the corresponding
equivalences over an arbitrary simplicial base. The colimit direction
for inclusions follows by restricting the actual representable right
fibration sections.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem trivialKanFibrations_sectionSpaceRestriction_of_contravariant
    {S X A B : SSet.{u}} (p : X ⟶ S) (hp : rightFibrations p) (b : B ⟶ S)
    (i : A ⟶ B) [Mono i]
    (hi : contravariantHEquivalences S (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)) :
    trivialKanFibrations (sectionSpaceRestriction i p b) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro K L g hg
  let : Mono g := hg
  constructor
  intro a c sq
  let U := Over.mk (i ≫ b)
  let V := Over.mk b
  let Z := Over.mk p
  let f : U ⟶ V := Over.homMk i rfl
  let a' : (sliceSimplicialTensor S K).obj V ⟶ Z :=
    (sliceSimplicialTensorHomEquiv V Z K).symm (sectionSpaceHomEquiv p b K a)
  let c' : (sliceSimplicialTensor S L).obj U ⟶ Z :=
    (sliceSimplicialTensorHomEquiv U Z L).symm (sectionSpaceHomEquiv p (i ≫ b) L c)
  have hComm : sliceSimplicialTensorMap f (𝟙 K) ≫ a' =
      sliceSimplicialTensorMap (𝟙 U) g ≫ c' := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    have hrestr := sectionSpaceHomEquiv_comp_restriction p b i a
    have hparam := sectionSpaceHomEquiv_comp_parameter p (i ≫ b) c g
    change (i ⊗ₘ 𝟙 K) ≫ (sectionSpaceHomEquiv p b K a).val =
      (𝟙 A ⊗ₘ g) ≫ (sectionSpaceHomEquiv p (i ≫ b) L c).val
    rw [tensorHom_id, id_tensorHom, ← hrestr, ← hparam, sq.w]
  let po := isPushout_sliceSimplicialPushoutProduct f g
  let e := po.desc a' c' hComm
  let t := sliceSimplicialPushoutProduct f g
  obtain ⟨hmono, hequiv⟩ := contravariantCofibrations_sliceSimplicialPushoutProduct f g
    ((contravariantCofibrations_iff f).2 (inferInstanceAs (Mono i))) hg
  let : Mono t.left := (contravariantCofibrations_iff t).1 hmono
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence t (hequiv (Or.inl hi)) hp e
  let l₀ := (sectionSpaceHomEquiv p b L).symm (sliceSimplicialTensorHomEquiv V Z L l)
  have eq₁ := congrArg Over.Hom.left (congrArg (sliceSimplicialPushoutProductInl f g ≫ ·) hl)
  have eq₂ := congrArg Over.Hom.left (congrArg (sliceSimplicialPushoutProductInr f g ≫ ·) hl)
  rw [← Category.assoc, po.inl_desc] at eq₁
  rw [← Category.assoc, po.inr_desc] at eq₂
  change ((sliceTensorPushoutSquare f g).inl ≫ (sliceTensorPushoutSquare f g).ι) ≫
    l.left = a'.left at eq₁
  change ((sliceTensorPushoutSquare f g).inr ≫ (sliceTensorPushoutSquare f g).ι) ≫
    l.left = c'.left at eq₂
  rw [Functor.PushoutObjObj.inl_ι] at eq₁
  rw [Functor.PushoutObjObj.inr_ι] at eq₂
  refine ⟨⟨l₀, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p b K).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    unfold l₀
    rw [Equiv.apply_symm_apply]
    exact (id_tensorHom B g ▸ eq₁)
  · apply (sectionSpaceHomEquiv p (i ≫ b) L).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction]
    unfold l₀
    rw [Equiv.apply_symm_apply]
    exact (tensorHom_id i L ▸ eq₂)



set_option backward.isDefEq.respectTransparency false in
private theorem geometric_sectionSpace_map_of_contravariant {S X : SSet.{u}}
    (p : X ⟶ S) (hp : rightFibrations p) {P Q : Over S} (f : P ⟶ Q) [Mono f.left]
    (hf : contravariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map f.op) := by
  obtain ⟨A, a, rfl⟩ := Over.mk_surjective P
  obtain ⟨B, b, rfl⟩ := Over.mk_surjective Q
  have aux {A B : SSet.{u}} (i : A ⟶ B) (a : A ⟶ S) (b : B ⟶ S)
      (h : i ≫ b = a) [Mono i]
      (hh : contravariantHEquivalences S (Over.homMk i h : Over.mk a ⟶ Over.mk b)) :
      simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map
        (Over.homMk i h : Over.mk a ⟶ Over.mk b).op) := by
    subst a
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    change trivialKanFibrations (sectionSpaceRestriction i p b ≫ eqToHom _)
    simpa only [eqToHom_refl, Category.comp_id] using
      trivialKanFibrations_sectionSpaceRestriction_of_contravariant p hp b i hh
  have h : (Over.homMk f.left f.w : Over.mk a ⟶ Over.mk b) = f := Over.OverMorphism.ext rfl
  simpa only [h] using aux f.left a b f.w (h.symm ▸ hf)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_sectionSpace_map_iff_homotopyInverse {S X : SSet.{u}}
    (p : X ⟶ S) (hp : rightFibrations p) {P Q : Over S} (f : P ⟶ Q) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map f.op) ↔
      HasSimplicialHomotopyInverse ((sectionSpaceFunctor p).map f.op) := by
  let : ((sectionSpaceFunctor p).obj (Opposite.op P)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration p hp P.hom
  let : ((sectionSpaceFunctor p).obj (Opposite.op Q)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration p hp Q.hom
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_sectionSpace_map_of_cofinal {S X : SSet.{u}} (p : X ⟶ S)
    (hp : rightFibrations p) {P Q : Over S} (f : P ⟶ Q) (hf : IsCofinal f.left) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map f.op) := by
  obtain ⟨M, i, t, hi, ht, hfac⟩ := (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations f.left).1 hf
  let V := Over.mk (t ≫ Q.hom)
  let i' : P ⟶ V := Over.homMk i (by
    change i ≫ t ≫ Q.hom = P.hom
    rw [← Category.assoc, hfac, f.w])
  let t' : V ⟶ Q := Over.homMk t rfl
  let G := sectionSpaceFunctor p
  have hIt : i' ≫ t' = f := Over.OverMorphism.ext hfac
  have ht' : (monomorphisms SSet.{u}).rlp t := by rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms ht'
  let s' : Q ⟶ V := Over.homMk s (by
    change s ≫ t ≫ Q.hom = Q.hom
    rw [← Category.assoc, hs, Category.id_comp])
  have hSt : s' ≫ t' = 𝟙 Q := Over.OverMorphism.ext hs
  let : Mono i'.left := mono_of_isRightAnodyne hi
  have hi' := geometric_sectionSpace_map_of_contravariant p hp i'
    (contravariantHEquivalences_of_isRightAnodyne i' hi)
  have hsA : IsRightAnodyne s := (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (rightAnodyneExtensions_of_section ht' s hs)
  let : Mono s'.left := mono_of_isRightAnodyne hsA
  have hs' := geometric_sectionSpace_map_of_contravariant p hp s'
    (contravariantHEquivalences_of_isRightAnodyne s' hsA)
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hT : W (G.map t'.op) := by
    apply W.of_postcomp _ (G.map s'.op) hs'
    rw [← G.map_comp, ← op_comp, hSt, op_id, G.map_id]
    exact W.id_mem _
  rw [← hIt, op_comp, G.map_comp]
  exact W.comp_mem _ _ hT hi'

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_sectionSpace_restriction_cone {S X A B : SSet.{u}}
    (p : X ⟶ S) (hp : rightFibrations p) (q : simplicialRightCone B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map
      (Over.homMk (simplicialRightConeFunctor.map i) rfl :
        Over.mk (simplicialRightConeFunctor.map i ≫ q) ⟶ Over.mk q).op) := by
  let c := simplicialRightConeFunctor.map i
  let a := simplicialRightConePoint.app A
  let b := simplicialRightConePoint.app B
  have hab : a ≫ c = b := by simpa using (simplicialRightConePoint.naturality i).symm
  let V := Over.mk (b ≫ q)
  let a' : V ⟶ Over.mk (c ≫ q) := Over.homMk a (by
    change a ≫ c ≫ q = b ≫ q
    rw [← Category.assoc, hab])
  let b' : V ⟶ Over.mk q := Over.homMk b rfl
  let c' : Over.mk (c ≫ q) ⟶ Over.mk q := Over.homMk c rfl
  let F := sectionSpaceFunctor p
  have he : a' ≫ c' = b' := Over.OverMorphism.ext hab
  let : Mono a'.left := mono_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint A)
  let : Mono b'.left := mono_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint B)
  have hA := geometric_sectionSpace_map_of_contravariant p hp a'
    (IsCofinal.contravariantHEquivalence
      (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint A)))
  have hB := geometric_sectionSpace_map_of_contravariant p hp b'
    (IsCofinal.contravariantHEquivalence
      (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint B)))
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W (F.map c'.op)
  apply W.of_postcomp (F.map c'.op) (F.map a'.op) hA
  rw [← F.map_comp, ← op_comp, he]
  exact hB


set_option backward.isDefEq.respectTransparency false in
/-- The colimit direction of **HTT Lemma 5.1.5.4** for an inclusion.
Contravariant equivalences over the original base preserve and reflect the
colimit condition for the specified cone after composition with any diagram. -/
theorem isColimitDiagram_iff_restrict_of_contravariant {S C A B : SSet.{u}}
    [C.Quasicategory] (i : A ⟶ B) [Mono i] (q : simplicialRightCone B ⟶ S) (F : S ⟶ C)
    (hi : contravariantHEquivalences S
      (Over.homMk i rfl : Over.mk (i ≫ simplicialRightConeDiagram.app B ≫ q) ⟶
        Over.mk (simplicialRightConeDiagram.app B ≫ q))) :
    IsColimitDiagram (q ≫ F) ↔
      IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q ≫ F) := by
  let c := simplicialRightConeFunctor.map i
  let a := simplicialRightConeDiagram.app A
  let b := simplicialRightConeDiagram.app B
  let q' := q ≫ F
  have hc : i ≫ b = a ≫ c := simplicialRightConeDiagram.naturality i
  let L := Over.mk (a ≫ c ≫ q')
  let R := Over.mk (b ≫ q')
  let LC := Over.mk (c ≫ q')
  let RC := Over.mk q'
  let top : L ⟶ R := Over.homMk i (by
    change i ≫ b ≫ q' = a ≫ c ≫ q'
    simpa only [Category.assoc] using congrArg (· ≫ q') hc)
  let bottom : LC ⟶ RC := Over.homMk c rfl
  let left : L ⟶ LC := Over.homMk a rfl
  let right : R ⟶ RC := Over.homMk b rfl
  have hsq : top ≫ right = left ≫ bottom := Over.OverMorphism.ext hc
  have ht : contravariantHEquivalences C top := by
    let G := Over.map F
    have ho := contravariantHEquivalences_over_map F
      (Over.homMk i rfl : Over.mk (i ≫ b ≫ q) ⟶ Over.mk (b ≫ q)) hi
    let hA : (i ≫ b ≫ q) ≫ F = a ≫ c ≫ q' := by
      simpa only [Category.assoc] using congrArg (· ≫ q') hc
    let hB : (b ≫ q) ≫ F = b ≫ q' := Category.assoc _ _ _
    let eA : G.obj (Over.mk (i ≫ b ≫ q)) ≅ L := Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (a ≫ c ≫ q') = (i ≫ b ≫ q) ≫ F
      rw [Category.id_comp, hA])
    let eB : G.obj (Over.mk (b ≫ q)) ≅ R := Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (b ≫ q') = (b ≫ q) ≫ F
      rw [Category.id_comp, hB])
    have he : (G.map (Over.homMk i rfl)) ≫ eB.hom = eA.hom ≫ top := by
      apply Over.OverMorphism.ext
      change i ≫ 𝟙 _ = 𝟙 _ ≫ i
      simp
    have heA : contravariantHEquivalences C eA.hom :=
      contravariantHEquivalences_of_rlp_monomorphisms eA.hom (rlp_of_isIso _ _)
    have heB : contravariantHEquivalences C eB.hom :=
      contravariantHEquivalences_of_rlp_monomorphisms eB.hom (rlp_of_isIso _ _)
    apply contravariantHEquivalences_of_precomp heA
    rw [← he]
    exact contravariantHEquivalences_of_comp ho heB
  rw [isColimitDiagram_iff_representableSectionRestriction, isColimitDiagram_iff_representableSectionRestriction]
  apply forall_congr'
  intro y
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  let H := sectionSpaceFunctor p
  have hp : rightFibrations p := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hw : H.map right.op ≫ H.map top.op = H.map bottom.op ≫ H.map left.op := by
    rw [← H.map_comp, ← op_comp, ← H.map_comp, ← op_comp, hsq]
  have hleft : H.map left.op = sectionSpaceRestriction a p (c ≫ q') := by
    change sectionSpaceRestriction a p (c ≫ q') ≫ eqToHom _ = _
    simp
  have hright : H.map right.op = sectionSpaceRestriction b p q' := by
    change sectionSpaceRestriction b p q' ≫ eqToHom _ = _
    simp
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction b p q') ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction a p (c ≫ q'))
  rw [← hright, ← hleft, ← geometric_sectionSpace_map_iff_homotopyInverse p hp right,
    ← geometric_sectionSpace_map_iff_homotopyInverse p hp left]
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let : Mono top.left := inferInstanceAs (Mono i)
  calc
    W (H.map right.op) ↔ W (H.map right.op ≫ H.map top.op) :=
      (W.postcomp_iff _ _ (geometric_sectionSpace_map_of_contravariant p hp top ht)).symm
    _ ↔ W (H.map bottom.op ≫ H.map left.op) := by rw [hw]
    _ ↔ W (H.map left.op) := W.precomp_iff _ _ (geometric_sectionSpace_restriction_cone p hp q' i)

end
end HigherToposTheory
