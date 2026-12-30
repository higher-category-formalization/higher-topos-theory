module

public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter7.CoherentGlobalSections

/-!
# The sheafification unit on compact opens

For a locally coherent space, the sheafification unit is an equivalence after
restriction to compact opens if the presheaf already satisfies the compact-open
sheaf condition. This concerns the unit of the given adjunction.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem isIso_map_reflectionUnit_of_lift
    {P S B : Type*} [Category P] [Category S] [Category B]
    {a : P ⥤ S} {i : S ⥤ P} (adj : a ⊣ i) (hi : i.FullyFaithful) (r : P ⥤ B) (x : P)
    (hr : ∀ (p : P) (s : S), Function.Bijective (r.map (X := p) (Y := i.obj s)))
    (s : S) (e : r.obj (i.obj s) ≅ r.obj x) :
    IsIso (r.map (adj.unit.app x)) := by
  let f := r.map (adj.unit.app x)
  have hpre (t : S) :
      Function.Bijective (fun k : r.obj (i.obj (a.obj x)) ⟶ r.obj (i.obj t) ↦ f ≫ k) := by
    have hcomp (g : a.obj x ⟶ t) : f ≫ r.map (i.map g) =
        r.map (adj.homEquiv x t g) := by
      rw [adj.homEquiv_unit, Functor.map_comp]
    constructor
    · intro k l hkl
      have hm := (hr (i.obj (a.obj x)) t).comp (hi.map_bijective (a.obj x) t)
      obtain ⟨g, rfl⟩ := hm.2 k
      obtain ⟨h, rfl⟩ := hm.2 l
      exact congrArg (fun z ↦ r.map (i.map z))
        ((adj.homEquiv x t).injective ((hr _ _).1 ((hcomp g).symm.trans (hkl.trans (hcomp h)))))
    · intro k
      obtain ⟨m, hm⟩ := (hr x t).2 k
      refine ⟨r.map (i.map ((adj.homEquiv x t).symm m)), (hcomp _).trans ?_⟩
      rw [Equiv.apply_symm_apply, hm]
  obtain ⟨g, hg⟩ := (hpre s).2 e.inv
  change f ≫ g = e.inv at hg
  have hleft : f ≫ (g ≫ e.hom) = 𝟙 _ := by rw [← Category.assoc, hg, Iso.inv_hom_id]
  refine ⟨⟨g ≫ e.hom, hleft, (hpre (a.obj x)).1 ?_⟩⟩
  change f ≫ ((g ≫ e.hom) ≫ f) = f ≫ 𝟙 _
  rw [← Category.assoc, hleft, Category.id_comp, Category.comp_id]

private theorem mapHomotopyCategory_comp_unit {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory f ⋙ mapHomotopyCategory g = mapHomotopyCategory (f ≫ g) :=
  (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm

section

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
  [QuasiSeparatedSpace X] [PrespectralSpace X]

omit [Small.{u} X] in
private theorem bijective_compactOpenRestriction_map
    (P : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).HomotopyCategory)
    (S : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    Function.Bijective ((mapHomotopyCategory ((pre (compactOpensInclusion X)).app spaces.{u})).map
      (X := P) (Y := (mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).obj S)) := by
  let B := nerve (Opens X)ᵒᵖ
  let C := spaces.{u}
  let i := (fullSubcategory B (compactOpenProperty X)).ι
  let e := FiniteLimitCompletion.preIso (compactOpensFullIso X) C
  have hcomp : (pre i).app C ≫ e.hom = (pre (compactOpensInclusion X)).app C := by
    change (pre i).app C ≫ (pre (compactOpensFullIso X).hom).app C = _
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, compactOpensFullIso_hom_ι]
  rw [← hcomp, ← mapHomotopyCategory_comp_unit]
  have hE := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1.ordinary.some
  apply Function.Bijective.comp (hE.map_bijective _ _)
  induction P using HomotopyCategory.rec with | mk P => ?_
  induction S using HomotopyCategory.rec with | mk S => ?_
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv B C).surjective P
  let G := sheafDiagram S
  have hG : functionSpaceVertexEquiv B C G = S.val := Equiv.apply_symm_apply _ _
  have hKan := ((isSheaf_iff_rightKanExtension_and_isCompactOpenSheaf G).1
    (isSheaf_sheafDiagram S)).1
  change Function.Bijective ((mapHomotopyCategory ((pre i).app C)).map
    (X := HomotopyCategory.mk (functionSpaceVertexEquiv B C F)) (Y := HomotopyCategory.mk S.val))
  rw [← hG]
  exact bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan _ F G (fun x ↦ (isRelativeLimitDiagram_terminal_iff _).1 (hKan.pointwise x))

/-- The actual sheafification unit is an isomorphism on the compact-open
basis whenever the original presheaf is already a sheaf on that basis. -/
theorem isIso_compactOpenRestriction_sheafification_unit
    {a : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ sheavesOfSpace X spaces.{u}}
    (adj : mapHomotopyCategory a ⊣ mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι)
    (F : nerve (Opens X)ᵒᵖ ⟶ spaces.{u})
    (hF : IsCompactOpenSheaf (compactOpensInclusion X ≫ F)) :
    IsIso ((mapHomotopyCategory ((pre (compactOpensInclusion X)).app spaces.{u})).map
      (adj.unit.app (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)))) := by
  let r := (pre (compactOpensInclusion X)).app spaces.{u}
  let x := functionSpaceVertexEquiv _ _ F
  let v : (compactOpenSheaves X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (compactOpensInclusion X ≫ F),
      (mem_compactOpenSheaves_vertex _).2 hF⟩
  obtain ⟨S, hS⟩ := surjective_coherentSheafRestriction_vertices X spaces.{u}
    exists_compactOpenLimit v
  have he : r.app (op ⦋0⦌) S.val = r.app (op ⦋0⦌) x := by
    have hι := ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentSheafRestriction_ι X spaces.{u}) (op ⦋0⦌)) S
    exact hι.symm.trans ((congrArg Subtype.val hS).trans (functionSpaceVertexEquiv_pre _ _).symm)
  have hobj :
      (mapHomotopyCategory r).obj ((mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).obj
        (HomotopyCategory.mk S)) = (mapHomotopyCategory r).obj (HomotopyCategory.mk x) :=
    congrArg HomotopyCategory.mk he
  have hi := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary.some
  exact isIso_map_reflectionUnit_of_lift adj hi (mapHomotopyCategory r) (HomotopyCategory.mk x)
    (bijective_compactOpenRestriction_map X) (HomotopyCategory.mk S) (eqToIso hobj)

end

end HigherToposTheory
