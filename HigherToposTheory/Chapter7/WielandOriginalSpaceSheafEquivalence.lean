module

public import HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit
public import HigherToposTheory.Chapter7.WielandRightExtensionCounit
public import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.WielandOrbitRestrictionSheaves
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit

/-! # The Wieland space-sheaf comparison

The original orbit site in HTT Warning 7.2.2.31 (printed p. 736) has a
finite-limit presentation by the site of finite continuous actions. We compare
the space sheaf quasicategories by the original restriction and its chosen
pointwise right extension, using the presheaf unit and counit on those sheaves.
-/

public section

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda
  homotopyPostcomp homEdge_homotopyPostcomp homEdge_homotopyPrecomp
  isIso_homMk_of_fullSubcategory_ι areHomotopic_of_homotopy)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

variable (p : ℕ) [Fact p.Prime]

local notation "OrbitSheaves" => (wielandInfinitySheaves p)
local notation "FiniteSheaves" => (SiteSheaves.sheavesOnSite (finiteInfinityTopology p))

/-- Restrict a finite-action space sheaf along the original orbit inclusion. -/
def finiteSheafOrbitRestriction :
    (FiniteSheaves : SSet) ⟶ (OrbitSheaves : SSet) :=
  Subcomplex.lift ((FiniteSheaves).ι ≫ orbitRestriction p) (by
    apply range_le_fullSubcategory_of_vertices
    intro G
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).2
        (orbitRestrictionPreservesSheaves p G.val
          ((GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf _ _).1 G.property))))

@[reassoc]
theorem finiteSheafOrbitRestriction_ι :
    finiteSheafOrbitRestriction p ≫ (OrbitSheaves).ι =
      (FiniteSheaves).ι ≫ orbitRestriction p :=
  Subcomplex.lift_ι _ _

/-- Extend an original orbit sheaf by the right adjoint selected by `orbitRightExtension`. -/
def chosenOrbitSheafRightExtension : (OrbitSheaves : SSet) ⟶ (FiniteSheaves : SSet) :=
  orbitSheafRightExtension (rightExtensionPreservesSheaves p (orbitRightExtension_adjunction p))

@[reassoc]
theorem chosenOrbitSheafRightExtension_ι :
    chosenOrbitSheafRightExtension p ≫ (FiniteSheaves).ι =
      (OrbitSheaves).ι ≫ orbitRightExtension p :=
  orbitSheafRightExtension_ι _

/-- The actual presheaf unit lifts to a natural equivalence on finite-action sheaves.
Its entire cylinder reads back through the finite-site sheaf inclusion. -/
theorem exists_finiteSheafRestrictionUnit :
    ∃ η : SSet.Homotopy (𝟙 (FiniteSheaves : SSet))
        (finiteSheafOrbitRestriction p ≫ chosenOrbitSheafRightExtension p),
      η.h ≫ (FiniteSheaves).ι = (finiteSheafOrbitRightExtensionUnit p).h ∧
      ∀ G, IsIso (homMk (homEdge η G)) := by
  let H := finiteSheafOrbitRightExtensionUnit p
  have hFull : ∃ P, FiniteSheaves = fullSubcategory (presheaves (nerve (FiniteSite p))) P :=
    ⟨_, rfl⟩
  obtain ⟨K, hK, h₀, h₁⟩ := SliceClassification.exists_cylinder_lift hFull H.h
    (𝟙 (FiniteSheaves : SSet)) (finiteSheafOrbitRestriction p ≫ chosenOrbitSheafRightExtension p)
    (H.h₀.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    (H.h₁.trans (by
      rw [Category.assoc, chosenOrbitSheafRightExtension_ι, finiteSheafOrbitRestriction_ι_assoc]))
  let η := simplicialHomotopyOfCylinder K h₀ h₁
  refine ⟨η, hK, fun G ↦ isIso_homMk_of_fullSubcategory_ι hFull _ ?_⟩
  have hh : (homEdge (homotopyPostcomp (FiniteSheaves).ι η) G).edge = (homEdge H G).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    exact congrArg (_ ≫ ·) hK
  rw [homEdge_homotopyPostcomp] at hh
  have hUnit : (homEdge H G).edge = ((orbitRightExtensionUnit p).component G.val).edge := by
    unfold H finiteSheafOrbitRightExtensionUnit
    rw [homEdge_homotopyPrecomp]
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda]
    exact ((orbitRightExtensionUnit p).component_yoneda G.val).symm
  exact isIso_homMk_of_edge_eq _ _ (hh.trans hUnit).symm (isIso_orbitRightExtensionUnit p G)

/-- The counit for the chosen presheaf right extension gives a natural equivalence
on the original orbit sheaves. The readback uses any proof of the same adjunction. -/
theorem exists_chosenOrbitSheafRightExtensionCounit
    (adj : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p)) :
    ∃ ε : SSet.Homotopy (chosenOrbitSheafRightExtension p ≫ finiteSheafOrbitRestriction p)
        (𝟙 (OrbitSheaves : SSet)),
      ε.h ≫ (OrbitSheaves).ι = ((OrbitSheaves).ι ▷ (Δ[1] : SSet.{1})) ≫
        (orbitRightExtensionCounit adj).h ∧
      ∀ F, IsIso (homMk (homEdge ε F)) := by
  let chosenAdj : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p) :=
    orbitRightExtension_adjunction p
  have hAdj : adj = chosenAdj := Subsingleton.elim _ _
  let hp := orbitRightExtension_pointwise p
  have hComposite : chosenOrbitSheafRightExtension p ≫ finiteSheafOrbitRestriction p =
      orbitSheafRoundTrip chosenAdj hp := by
    apply (cancel_mono (OrbitSheaves).ι).1
    rw [Category.assoc, finiteSheafOrbitRestriction_ι, chosenOrbitSheafRightExtension_ι_assoc,
      orbitSheafRoundTrip_ι]
  rw [hAdj, hComposite]
  exact exists_orbitSheafRightExtensionCounit chosenAdj hp

/-- The original orbit restriction and its chosen right extension are inverse
equivalences of space-sheaf quasicategories. -/
theorem categoricalEquivalences_finiteSheafOrbitRestriction :
    categoricalEquivalences (finiteSheafOrbitRestriction p) := by
  let : (FiniteSheaves : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (OrbitSheaves : SSet).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, _, hη⟩ := exists_finiteSheafRestrictionUnit p
  obtain ⟨ε, _, hε⟩ :=
    exists_chosenOrbitSheafRightExtensionCounit p (orbitRightExtension_adjunction p)
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨chosenOrbitSheafRightExtension p,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_homotopy η hη).symm,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_homotopy ε hε)⟩

/-- The 1-localicity of the finite-action space-sheaf topos transfers along the
original orbit restriction. -/
theorem isLocalic_wielandInfinitySheaves :
    IsLocalic.{0, 1} 1 (OrbitSheaves : SSet) := by
  let : (OrbitSheaves : SSet).Quasicategory := fullSubcategory_quasicategory _
  exact (isLocalic_finiteInfinitySheaves p).of_categoricalEquivalences
    (categoricalEquivalences_finiteSheafOrbitRestriction p)

end

end HigherToposTheory.WielandProfiniteSite.SieveComponents
