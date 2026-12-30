module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.CWComplexHomotopyCategory
import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Category.TopCat.EpiMono
/-!
# Based finite domination of compact connected Kan complexes

The finite subcomplex supplied by compactness yields both a continuous homotopy section and
a based splitting, at the image of a vertex of that same source.
-/

open CategoryTheory Limits SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.CWComplexHomotopyCategory
open scoped Topology

universe u

namespace HigherToposTheory.WallPiOneDomination

noncomputable section

private abbrev Q := toKanHomotopyCategory.{u}
private abbrev W := simplicialGeometricWeakEquivalences.{u}
private abbrev R := cgGeometricRealization.{u} ⋙ toGeometricHomotopyCategory.{u}

private theorem realization_inverts : W.IsInvertedBy R := by
  intro A B f hf
  exact Localization.inverts toGeometricHomotopyCategory cgWeakEquivalences _
    ((cgGeometricRealization_weakEquivalence_iff f).2 hf)

/-- A section in the Kan localization gives a continuous section of the actual realization
map up to homotopy. -/
theorem exists_realization_homotopySection {A B : SSet.{u}} (f : A ⟶ B)
    (hf : IsSplitEpi (toKanHomotopyCategory.map f)) :
    ∃ s : C(toTop.obj B, toTop.obj A),
      ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _) := by
  let := hf
  let L := Localization.lift R realization_inverts Q
  let : Localization.Lifting Q W R L := Localization.liftingLift _ _ _
  let e := Localization.Lifting.iso Q W R L
  let F := homotopyCategoryOfSpacesEquivGeometric.{u}.functor
  let : F.IsEquivalence := Equivalence.isEquivalence_functor homotopyCategoryOfSpacesEquivGeometric
  let t : F.obj (ofRealization B) ⟶ F.obj (ofRealization A) :=
    (e.app B).inv ≫ L.map (section_ (Q.map f)) ≫ (e.app A).hom
  have hn : (e.app A).hom ≫ R.map f = L.map (Q.map f) ≫ (e.app B).hom :=
    (e.hom.naturality f).symm
  have ht : t ≫ R.map f = 𝟙 _ := by
    change ((e.app B).inv ≫ L.map (section_ (Q.map f)) ≫ (e.app A).hom) ≫ R.map f =
      𝟙 (R.obj B)
    calc
      _ = (e.app B).inv ≫ L.map (section_ (Q.map f)) ≫ (L.map (Q.map f) ≫ (e.app B).hom) := by
        simp only [Category.assoc, hn]
      _ = (e.app B).inv ≫ L.map (section_ (Q.map f) ≫ Q.map f) ≫ (e.app B).hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = _ := by simp
  obtain ⟨s, hs⟩ :=
    Quotient.mk_surjective ((homEquivHomotopyClasses (ofRealization B) (ofRealization A))
      (F.preimage t))
  have hclass : homClass (X := ofRealization B) (Y := ofRealization A) s = F.preimage t :=
    (homEquivHomotopyClasses _ _).injective ((homEquivHomotopyClasses_homClass s).trans hs)
  refine ⟨s, (homClass_eq_iff (X := ofRealization B) (Y := ofRealization B) _ _).1 ?_⟩
  let r : C((ofRealization A).obj.obj, (ofRealization B).obj.obj) := (toTop.map f).hom
  change homClass (X := ofRealization B) (Y := ofRealization B) (r.comp s) =
    homClass (X := ofRealization B) (Y := ofRealization B) (ContinuousMap.id _)
  rw [homClass_comp (Y := ofRealization A), homClass_id, hclass]
  apply F.map_injective
  rw [Functor.map_comp, Functor.map_preimage, F.map_id]
  exact ht

/-- Conjugating by the basepoint trajectory of the homotopy gives a based splitting. -/
theorem fundamentalGroup_section_of_homotopySection
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : C(B, A)) (H : (f.comp s).Homotopy (ContinuousMap.id B)) (x : B) :
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)).toMonoidHom.comp
      (FundamentalGroup.map f (s x))).comp (FundamentalGroup.map s x) = MonoidHom.id _ := by
  let α := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let e := (Groupoid.isoEquivHom (FundamentalGroupoid.mk (f (s x))) (FundamentalGroupoid.mk x)).symm
    (Path.Homotopic.Quotient.mk (H.evalAt x))
  apply MonoidHom.ext
  intro a
  change e.conj (FundamentalGroup.map f (s x) (FundamentalGroup.map s x a)) = a
  apply End.ext
  have hn := α.naturality a.asHom
  change (FundamentalGroupoid.map (f.comp s)).map a.asHom ≫ e.hom =
    e.hom ≫ (FundamentalGroupoid.map (ContinuousMap.id B)).map a.asHom at hn
  have hm : (FundamentalGroupoid.map (f.comp s)).map a.asHom =
      (FundamentalGroupoid.map f).map ((FundamentalGroupoid.map s).map a.asHom) :=
    Path.Homotopic.Quotient.map_comp
  have hi : (FundamentalGroupoid.map (ContinuousMap.id B)).map a.asHom = a.asHom := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
    rw [← hp]
    exact congrArg Path.Homotopic.Quotient.mk p.map_id
  rw [hm, hi] at hn
  rw [Iso.conj_apply_asHom]
  let b : FundamentalGroupoid.mk (f (s x)) ⟶ FundamentalGroupoid.mk (f (s x)) :=
    (FundamentalGroupoid.map f).map ((FundamentalGroupoid.map s).map a.asHom)
  change e.inv ≫ b ≫ e.hom = a.asHom
  have h : b ≫ e.hom = e.hom ≫ a.asHom := hn
  exact (congrArg (fun k ↦ e.inv ≫ k) h).trans (Iso.inv_hom_id_assoc e a.asHom)

/-- The same splitting can be based at any source point joined to the section's image point. -/
theorem fundamentalGroup_section_of_homotopySection_of_path
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : C(B, A)) (H : (f.comp s).Homotopy (ContinuousMap.id B))
    (x : B) {y : A} (δ : Path y (s x)) :
    let p := (δ.map f.continuous).trans (H.evalAt x)
    let σ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.comp
      (FundamentalGroup.map s x)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map f y)).comp σ = MonoidHom.id _ := by
  let F := FundamentalGroupoid.map f
  let i := (Groupoid.isoEquivHom (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk (s x))).symm
    (Path.Homotopic.Quotient.mk δ)
  let j : F.obj (FundamentalGroupoid.mk (s x)) ≅ FundamentalGroupoid.mk x :=
    (Groupoid.isoEquivHom (FundamentalGroupoid.mk (f (s x))) (FundamentalGroupoid.mk x)).symm
    (Path.Homotopic.Quotient.mk (H.evalAt x))
  let p := (δ.map f.continuous).trans (H.evalAt x)
  let k : F.obj (FundamentalGroupoid.mk y) ≅ FundamentalGroupoid.mk x :=
    (Groupoid.isoEquivHom (FundamentalGroupoid.mk (f y)) (FundamentalGroupoid.mk x)).symm
    (Path.Homotopic.Quotient.mk p)
  have hp : k = F.mapIso i ≪≫ j := by
    apply Iso.ext
    rfl
  apply MonoidHom.ext
  intro a
  let b := FundamentalGroup.map s x a
  change k.conj (F.mapEnd _ (i.conj.symm b)) = a
  rw [hp, Iso.trans_conj]
  have hc : (F.mapIso i).conj (F.mapEnd _ (i.conj.symm b)) = F.mapEnd _ b := by
    apply End.ext
    rw [← F.map_conj]
    simp
  rw [hc]
  exact DFunLike.congr_fun (fundamentalGroup_section_of_homotopySection f s H x) a

/-- For path-connected target, the section lands in one simplicial component. -/
theorem exists_component_realization_homotopySection {A B : SSet.{u}} (f : A ⟶ B)
    [PathConnectedSpace (toTop.obj B)] (x : toTop.obj B)
    (s : C(toTop.obj B, toTop.obj A))
    (hs : ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)) :
    ∃ c : π₀ A, ∃ t : C(toTop.obj B, toTop.obj (componentSubcomplex (· = c) : SSet.{u})),
      ((toTop.map ((componentSubcomplex (· = c)).ι ≫ f)).hom.comp t).Homotopic
        (ContinuousMap.id _) := by
  let D (c : π₀ A) : TopCat.{u} := toTop.obj (componentSubcomplex (· = c) : SSet.{u})
  let e : (Σ c, D c) ≃ₜ toTop.obj A :=
    TopCat.homeoOfIso ((TopCat.sigmaIsoSigma D).symm ≪≫ realizationComponentCoproductIso A)
  let g : C(toTop.obj B, Σ c, D c) := ⟨fun z ↦ e.symm (s z), e.symm.continuous.comp s.continuous⟩
  let c := (g x).1
  let : TopologicalSpace (π₀ A) := ⊥
  let : DiscreteTopology (π₀ A) := ⟨rfl⟩
  have hIndex : Continuous (Sigma.fst : (Σ c, D c) → π₀ A) :=
    continuous_sigma fun _ ↦ continuous_const
  have hc (z : toTop.obj B) : (g z).1 = c :=
    TotallyDisconnectedSpace.eq_of_continuous _ (hIndex.comp g.continuous) z x
  let t' (z : toTop.obj B) : D c := hc z ▸ (g z).2
  have hcast (w : Σ i, D i) (j : π₀ A) (h : w.1 = j) :
      (⟨j, h ▸ w.2⟩ : Σ i, D i) = w := by
    obtain ⟨i, w⟩ := w
    cases h
    rfl
  have ht' (z : toTop.obj B) : (⟨c, t' z⟩ : Σ c, D c) = g z := hcast (g z) c (hc z)
  have hEmb : Topology.IsEmbedding (@Sigma.mk (π₀ A) (fun i ↦ (D i : Type u)) c) :=
    Topology.IsEmbedding.sigmaMk
  let t : C(toTop.obj B, D c) := ⟨t', hEmb.continuous_iff.2 (by
    change Continuous (fun z ↦ (⟨c, t' z⟩ : Σ c, D c))
    simpa only [ht'] using g.continuous)⟩
  have he (w : D c) : e ⟨c, w⟩ = toTop.map (componentSubcomplex (· = c)).ι w := by
    change (realizationComponentCoproductIso A).hom ((TopCat.sigmaIsoSigma D).inv ⟨c, w⟩) = _
    rw [TopCat.sigmaIsoSigma_inv_apply]
    exact ConcreteCategory.congr_hom (sigma_ι_realizationComponentCoproductIso_hom A c) w
  refine ⟨c, t, ?_⟩
  have hcomp : (toTop.map ((componentSubcomplex (· = c)).ι ≫ f)).hom.comp t =
      (toTop.map f).hom.comp s := by
    ext z
    change toTop.map ((componentSubcomplex (· = c)).ι ≫ f) (t' z) = toTop.map f (s z)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ← he, ht']
    exact congrArg (toTop.map f) (e.apply_symm_apply (s z))
  exact hcomp.symm ▸ hs

/-- A compact Kan complex with path-connected realization is dominated by the realization of an
actual finite connected subcomplex. -/
theorem exists_finite_connected_subcomplex_realization_homotopySection (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    [PathConnectedSpace (toTop.obj X.obj)] (x : toTop.obj X.obj) :
    ∃ K : X.obj.Subcomplex, SSet.Finite (K : SSet.{u}) ∧
      PathConnectedSpace (toTop.obj (K : SSet.{u})) ∧
      ∃ s : C(toTop.obj X.obj, toTop.obj (K : SSet.{u})),
        ((toTop.map K.ι).hom.comp s).Homotopic (ContinuousMap.id _) := by
  obtain ⟨Y, hY, hsplit⟩ := exists_finite_subcomplex_isSplitEpi_of_isCompactObject X hX
  let := hY
  obtain ⟨s, hs⟩ := exists_realization_homotopySection Y.ι hsplit
  obtain ⟨c, t, ht⟩ := exists_component_realization_homotopySection Y.ι x s hs
  let D := componentSubcomplex (X := (Y : SSet.{u})) (· = c)
  let f := D.ι ≫ Y.ι
  let K := Subcomplex.range f
  let e : toTop.obj (D : SSet.{u}) ≃ₜ toTop.obj (K : SSet.{u}) :=
    TopCat.homeoOfIso (toTop.mapIso (asIso (Subcomplex.toRange f)))
  let k : C(toTop.obj (D : SSet.{u}), toTop.obj (K : SSet.{u})) := ⟨e, e.continuous⟩
  let := pathConnectedSpace_toTop_componentSubcomplex (Y : SSet.{u}) c
  refine ⟨K, SSet.finite_of_mono (inv (Subcomplex.toRange f)), ?_, k.comp t, ?_⟩
  · exact e.surjective.pathConnectedSpace e.continuous
  · have he : (toTop.map K.ι).hom.comp (k.comp t) = (toTop.map f).hom.comp t := by
      ext z
      change (toTop.map K.ι) (toTop.map (Subcomplex.toRange f) (t z)) = (toTop.map f) (t z)
      exact ConcreteCategory.congr_hom
        ((toTop.map_comp _ _).symm.trans (congrArg toTop.map (Subcomplex.toRange_ι f))) (t z)
    exact he.symm ▸ ht

/-- Every point of a simplicial realization is joined to a realized vertex. -/
public theorem exists_realizedVertex_path {A : SSet.{u}} (a : toTop.obj A) :
    ∃ v : A _⦋0⦌, Nonempty (Path (realizedVertex v) a) := by
  let e := realizationComponentEquiv A
  obtain ⟨v, hv⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk a))
  have h : ZerothHomotopy.mk (realizedVertex v) = ZerothHomotopy.mk a := by
    rw [← realizationComponentEquiv_mk, hv]
    exact e.apply_symm_apply _
  have h' : Joined (realizedVertex v) a := Quotient.exact h
  exact ⟨v, h'⟩

private theorem split_fundamentalGroup_at_vertex_of_realization_homotopySection
    {A B : SSet.{u}} (f : A ⟶ B) (x : toTop.obj B) (s : C(toTop.obj B, toTop.obj A))
    (hs : ((toTop.map f).hom.comp s).Homotopic (ContinuousMap.id _)) :
    ∃ v : A _⦋0⦌, ∃ p : Path (toTop.map f (realizedVertex v)) x,
      ∃ σ : FundamentalGroup (toTop.obj B) x →* FundamentalGroup (toTop.obj A) (realizedVertex v),
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
          (FundamentalGroup.map (toTop.map f).hom (realizedVertex v))).comp σ = MonoidHom.id _ := by
  obtain ⟨H⟩ := hs
  obtain ⟨v, ⟨δ⟩⟩ := exists_realizedVertex_path (s x)
  exact ⟨v, (δ.map (toTop.map f).hom.continuous).trans (H.evalAt x),
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.comp
      (FundamentalGroup.map s x),
    fundamentalGroup_section_of_homotopySection_of_path (toTop.map f).hom s H x δ⟩

/-- The same finite connected subcomplex gives a continuous homotopy section and a right inverse
on fundamental groups at the image of a source vertex. -/
public theorem exists_finite_connected_subcomplex_homotopySection_and_split_fundamentalGroup
    (X : KanCat.{u}) (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    [PathConnectedSpace (toTop.obj X.obj)] (x : toTop.obj X.obj) :
    ∃ Y : X.obj.Subcomplex, SSet.Finite (Y : SSet.{u}) ∧
      PathConnectedSpace (toTop.obj (Y : SSet.{u})) ∧
      (∃ s : C(toTop.obj X.obj, toTop.obj (Y : SSet.{u})),
        ((toTop.map Y.ι).hom.comp s).Homotopic (ContinuousMap.id _)) ∧
      ∃ y : (Y : SSet.{u}) _⦋0⦌, Nonempty (Path (toTop.map Y.ι (realizedVertex y)) x) ∧
        ∃ σ : FundamentalGroup (toTop.obj X.obj) (toTop.map Y.ι (realizedVertex y)) →*
            FundamentalGroup (toTop.obj (Y : SSet.{u})) (realizedVertex y),
          (FundamentalGroup.map (toTop.map Y.ι).hom (realizedVertex y)).comp σ = MonoidHom.id _ := by
  obtain ⟨Y, hY, hconn, s, hs⟩ :=
    exists_finite_connected_subcomplex_realization_homotopySection X hX x
  obtain ⟨y, p, σ, hσ⟩ :=
    split_fundamentalGroup_at_vertex_of_realization_homotopySection Y.ι x s hs
  let transport := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  refine ⟨Y, hY, hconn, ⟨s, hs⟩, y, ⟨p⟩, σ.comp transport.toMonoidHom, MonoidHom.ext ?_⟩
  intro a
  apply transport.injective
  exact DFunLike.congr_fun hσ (transport a)

end

end HigherToposTheory.WallPiOneDomination
