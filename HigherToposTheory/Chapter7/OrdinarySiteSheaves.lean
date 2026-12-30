module

public import HigherToposTheory.Chapter7.OrdinaryTruncatedPresheaves
public import HigherToposTheory.Chapter6.TruncatedObjectLocality
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Ordinary sheaves as ambient zero-truncated local presheaves

Let `I` be a small ordinary category and `C = nerve I`. A Grothendieck topology on the ordinary
homotopy category of `C` determines the actual covering monomorphisms of the corresponding
infinity topology. A zero-truncated presheaf of spaces is local for those monomorphisms exactly
when its corresponding small ordinary presheaf is a sheaf. The ordinary presheaf equivalence
therefore restricts to an equivalence with the ordinary category of sheaves.

The proof composes the Book's actual locality test for zero-truncated targets, the natural
comparison of actual sieve monomorphisms with ordinary sieve inclusions, and the ordinary
presheaf equivalence. Source: [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and [Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754), IAS April 2017,
Hub #3954. The ambient truncation condition is explicit; the internal truncation comparison for
an arbitrary sheaf infinity-category is a separate step.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.OrdinarySieveComparison HigherToposTheory.OrdinaryTruncatedPresheaves
open HigherToposTheory.LocalEquivalences HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.OrdinarySiteSheaves

noncomputable section

/-- The ordinary sheaf condition is the bijectivity of precomposition by each covering sieve
inclusion into its representable. -/
theorem ordinarySheaf_iff_bijective {D : Type u} [SmallCategory D]
    (J : CategoryTheory.GrothendieckTopology D) (P : Dᵒᵖ ⥤ Type u) :
    Presheaf.IsSheaf J P ↔ ∀ (c : D) (S : Sieve c), S ∈ J c →
      Function.Bijective (fun g : yoneda.obj c ⟶ P ↦ S.functorInclusion ≫ g) := by
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h c S hS
    exact (Function.bijective_iff_existsUnique _).2
      (Presieve.isSheafFor_iff_yonedaSheafCondition.1 (h S hS))
  · intro h c S hS
    exact Presieve.isSheafFor_iff_yonedaSheafCondition.2
      ((Function.bijective_iff_existsUnique _).1 (h c S hS))

/-- Full faithfulness transports the bijection test for precomposition. -/
private theorem bijective_precomp_iff_of_fullyFaithful {A B : Type*} [Category A] [Category B]
    {F : A ⥤ B} (ff : F.FullyFaithful) {a b : A} (m : a ⟶ b) (z : A) :
    Function.Bijective (fun g : b ⟶ z ↦ m ≫ g) ↔
      Function.Bijective (fun g : F.obj b ⟶ F.obj z ↦ F.map m ≫ g) := by
  have h : (fun g : F.obj b ⟶ F.obj z ↦ F.map m ≫ g) ∘ F.map =
      F.map ∘ (fun g : b ⟶ z ↦ m ≫ g) := by
    funext g
    exact (F.map_comp m g).symm
  calc
    Function.Bijective (fun g : b ⟶ z ↦ m ≫ g) ↔
        Function.Bijective (F.map ∘ (fun g : b ⟶ z ↦ m ≫ g)) :=
      ((ff.map_bijective a z).of_comp_iff' _).symm
    _ ↔ Function.Bijective ((fun g : F.obj b ⟶ F.obj z ↦ F.map m ≫ g) ∘ F.map) := by rw [h]
    _ ↔ _ := (ff.map_bijective b z).of_comp_iff _

/-- Precomposition bijectivity is invariant under an isomorphism of arrows. -/
private theorem bijective_precomp_iff_of_comm {D : Type*} [Category D]
    {a b a' b' : D} (m : a ⟶ b) (n : a' ⟶ b') (i : a ≅ a') (j : b ≅ b')
    (w : m ≫ j.hom = i.hom ≫ n) (z : D) :
    Function.Bijective (fun g : b ⟶ z ↦ m ≫ g) ↔
      Function.Bijective (fun g : b' ⟶ z ↦ n ≫ g) := by
  let ei : (a ⟶ z) ≃ (a' ⟶ z) := i.homCongr (Iso.refl z)
  let ej : (b ⟶ z) ≃ (b' ⟶ z) := j.homCongr (Iso.refl z)
  have hw : i.inv ≫ m ≫ j.hom = n := by
    rw [w, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  have h : (fun g : b' ⟶ z ↦ n ≫ g) = ei ∘ (fun g : b ⟶ z ↦ m ≫ g) ∘ ej.symm := by
    funext g
    simp [ei, ej, Iso.homCongr_apply, ← Category.assoc, hw]
  rw [h]
  exact (((ei.bijective.of_comp_iff' _).trans (ej.symm.bijective.of_comp_iff _))).symm

variable (I : Type u) [SmallCategory I]

/-- Pull the ordinary topology on the homotopy category back to the actual infinity site. -/
@[expose] def topology (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :
    InfinityGrothendieckTopology (nerve I) :=
  (infinityGrothendieckTopologyEquivHomotopy (nerve I)).symm J

private theorem mem_cover_iff (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory)
    (c : (nerve I) _⦋0⦌) (S : Sieve (HomotopyCategory.mk c)) :
    sieveEquivObjectSieve c S ∈ (topology I J).sieves c ↔ S ∈ J (HomotopyCategory.mk c) := by
  change (sieveEquivObjectSieve c).symm (sieveEquivObjectSieve c S) ∈ J _ ↔ _
  rw [OrderIso.symm_apply_apply]

/-- The source of a monomorphism into an ordinary-nerve representable is zero-truncated. -/
theorem isTruncatedObject_sieve_source {c : (nerve I) _⦋0⦌}
    {U : (presheaves (nerve I)) _⦋0⦌} {m : Edge U (printedYonedaVertex c)}
    (hm : IsMonomorphism m) : IsTruncatedObject 0 U :=
  (isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_printedYonedaVertex_nerve I c) m).2
    ((show IsTruncatedMorphism (-1) m from hm).mono (by decide))

/-- Precomposition by an actual sieve monomorphism into a zero-truncated presheaf is bijective
exactly when ordinary restriction along the corresponding sieve inclusion is bijective. -/
theorem sieve_precomp_iff (F : TruncatedPresheaves I) {c : (nerve I) _⦋0⦌}
    {U : (presheaves (nerve I)) _⦋0⦌} (m : Edge U (printedYonedaVertex c))
    (hm : IsMonomorphism m) (S : Sieve (HomotopyCategory.mk c))
    (hS : CorrespondsToSieve (sieveEquivObjectSieve c S) (SSet.yonedaEquiv.symm m.edge)) :
    Function.Bijective (fun g : HomotopyCategory.mk (printedYonedaVertex c) ⟶ F.obj ↦ homMk m ≫ g) ↔
      Function.Bijective (fun g : yoneda.obj (HomotopyCategory.mk c) ⟶
        (ordinaryPresheaf I).obj F ↦ S.functorInclusion ≫ g) := by
  let U₀ : TruncatedPresheaves I := ⟨HomotopyCategory.mk U, isTruncatedObject_sieve_source I hm⟩
  let V₀ : TruncatedPresheaves I := ⟨HomotopyCategory.mk (printedYonedaVertex c),
    isTruncatedObject_printedYonedaVertex_nerve I c⟩
  let m₀ : U₀ ⟶ V₀ := ObjectProperty.homMk (homMk m)
  let O := ordinaryPresheaf I
  let L := (Functor.whiskeringRight (nerve I).HomotopyCategoryᵒᵖ (Type u) (Type (u + 1))).obj
    uliftFunctor.{u + 1, u}
  let ffL : L.FullyFaithful := (fullyFaithfulULiftFunctor.{u + 1, u}).whiskeringRight _
  let liftedU : L.obj (O.obj U₀) ≅ L.obj S.functor :=
    ((liftedComparison I).app U₀).symm ≪≫ sieveIso m S hS hm
  let liftedV : L.obj (O.obj V₀) ≅ L.obj (yoneda.obj (HomotopyCategory.mk c)) :=
    ((liftedComparison I).app V₀).symm ≪≫ representableIso (nerve I) (HomotopyCategory.mk c)
  let uIso : O.obj U₀ ≅ S.functor := ffL.preimageIso liftedU
  let vIso : O.obj V₀ ≅ yoneda.obj (HomotopyCategory.mk c) := ffL.preimageIso liftedV
  have hnat : L.map (O.map m₀) ≫ (liftedComparison I).inv.app V₀ =
      (liftedComparison I).inv.app U₀ ≫ (restrictedHom (nerve I)).map (homMk m) :=
    (liftedComparison I).inv.naturality m₀
  have hcomm : (restrictedHom (nerve I)).map (homMk m) ≫
      (representableIso (nerve I) (HomotopyCategory.mk c)).hom =
      (sieveIso m S hS hm).hom ≫ L.map S.functorInclusion :=
    sieveIso_commutes m S hS hm
  have hwL : L.map (O.map m₀) ≫ liftedV.hom = liftedU.hom ≫ L.map S.functorInclusion := by
    change L.map (O.map m₀) ≫ ((liftedComparison I).inv.app V₀ ≫
      (representableIso (nerve I) (HomotopyCategory.mk c)).hom) =
      ((liftedComparison I).inv.app U₀ ≫ (sieveIso m S hS hm).hom) ≫ L.map S.functorInclusion
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (representableIso (nerve I) (HomotopyCategory.mk c)).hom) hnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((liftedComparison I).inv.app U₀ ≫ ·) hcomm).trans (Category.assoc _ _ _).symm)))
  have hw : O.map m₀ ≫ vIso.hom = uIso.hom ≫ S.functorInclusion := by
    apply ffL.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (L.map (O.map m₀) ≫ ·) (ffL.map_preimage liftedV.hom)).trans
      (hwL.trans (congrArg (· ≫ L.map S.functorInclusion) (ffL.map_preimage liftedU.hom).symm))
  have ff : O.FullyFaithful := by
    change (ordinaryPresheaf I).FullyFaithful
    rw [← ordinaryPresheafEquivalence_functor]
    exact (ordinaryPresheafEquivalence I).fullyFaithfulFunctor
  have h₁ := bijective_precomp_iff_of_fullyFaithful
    (truncatedObjectProperty 0 (printedPresheaves (nerve I))).fullyFaithfulι m₀ F
  exact h₁.symm.trans ((bijective_precomp_iff_of_fullyFaithful ff m₀ F).trans
    (bijective_precomp_iff_of_comm _ _ uIso vIso hw (O.obj F)))

private theorem isMonomorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]

/-- For an ambient zero-truncated presheaf of spaces on an ordinary nerve, actual locality
for the covering subobject maps is equivalent to the ordinary sheaf condition on its small
presheaf of sets. -/
theorem isLocal_iff_ordinarySheaf
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory)
    {F : (presheaves (nerve I)) _⦋0⦌} (hF : IsTruncatedObject 0 F) :
    IsLocal (coveringSubobjectMaps (topology I J)) F ↔
      Presheaf.IsSheaf J ((ordinaryPresheaf I).obj ⟨HomotopyCategory.mk F, hF⟩) := by
  let F₀ : TruncatedPresheaves I := ⟨HomotopyCategory.mk F, hF⟩
  change IsLocal (coveringSubobjectMaps (topology I J)) F ↔
    Presheaf.IsSheaf J ((ordinaryPresheaf I).obj F₀)
  rw [ordinarySheaf_iff_bijective]
  constructor
  · intro h c S hc
    induction c using HomotopyCategory.rec with
    | mk c =>
      obtain ⟨U, m, hm, hfac⟩ := SieveSubobjects.exists_isMonomorphism_forall_iff S
      have hCorr := (SieveSubobjects.correspondsToSieve_iff S m).2 hfac
      let w := SSet.yonedaEquiv.symm m.edge
      have hw : w ∈ coveringSubobjectMaps (topology I J) := by
        have heq : (edgeOfMap w).edge = m.edge := Equiv.apply_symm_apply _ _
        exact ⟨(isMonomorphism_iff_of_edge_eq heq).2 hm, c, sieveEquivObjectSieve c S,
          (mem_cover_iff I J c S).2 hc, hCorr⟩
      have hpre := (isLocal_iff_nativePrecomposition _ F).1 h w hw
      have hRep : IsEquivalenceEdge (representedEdge F w) :=
        (isIso_nativePrecomposition_iff_representedEdge F w).1 hpre
      have hBij := (isEquivalenceEdge_representedEdge_iff_bijective m hF).1 hRep
      exact (sieve_precomp_iff I F₀ m hm S hCorr).1 hBij
  · intro h
    apply (isLocal_iff_nativePrecomposition _ F).2
    intro w hw
    obtain ⟨hm₀, c, R, hCover, hCorr⟩ := hw
    let S := (sieveEquivObjectSieve c).symm R
    have hRs : sieveEquivObjectSieve c S = R := OrderIso.apply_symm_apply _ _
    have hCov : S ∈ J (HomotopyCategory.mk c) :=
      (mem_cover_iff I J c S).1 (hRs.symm ▸ hCover)
    let m : Edge (edgeVertex w 0) (printedYonedaVertex c) :=
      (edgeOfMap w).ofEq rfl hCorr.1
    have hm : IsMonomorphism m := (isMonomorphism_iff_of_edge_eq (e := edgeOfMap w) (e' := m) rfl).1 hm₀
    have hwEq : SSet.yonedaEquiv.symm m.edge = w := Equiv.symm_apply_apply _ _
    have hCorr' : CorrespondsToSieve (sieveEquivObjectSieve c S) (SSet.yonedaEquiv.symm m.edge) := by
      rw [hRs, hwEq]
      exact hCorr
    have hBij := (sieve_precomp_iff I F₀ m hm S hCorr').2 (h _ S hCov)
    have hRep := (isEquivalenceEdge_representedEdge_iff_bijective m hF).2 hBij
    exact (isIso_nativePrecomposition_iff_representedEdge F w).2 (hwEq ▸ hRep)

/-- Ambient zero-truncated presheaves which satisfy the actual site-local condition. -/
@[expose] def localProperty
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :
    ObjectProperty (TruncatedPresheaves I) :=
  fun F ↦ IsLocal (coveringSubobjectMaps (topology I J)) (HomotopyCategory.objEquiv F.obj)

/-- The ordinary full subcategory of ambient zero-truncated site-local presheaves. -/
abbrev AmbientLocalSheaves (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :=
  (localProperty I J).FullSubcategory

/-- On the entire zero-truncated full subcategory, the local property is the ordinary sheaf
property under the established ordinary presheaf equivalence. -/
theorem localProperty_iff_isSheaf
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) (F : TruncatedPresheaves I) :
    localProperty I J F ↔ Presheaf.IsSheaf J ((ordinaryPresheaf I).obj F) := by
  obtain ⟨F, hF⟩ := F
  induction F using HomotopyCategory.rec with
  | mk F => exact isLocal_iff_ordinarySheaf I J hF

/-- The ordinary presheaf functor restricted to ambient zero-truncated site-local presheaves. -/
@[expose] def ordinarySheavesFunctor
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :
    AmbientLocalSheaves I J ⥤ CategoryTheory.Sheaf J (Type u) :=
  ObjectProperty.lift _ ((localProperty I J).ι ⋙ ordinaryPresheaf I)
    (fun F ↦ (localProperty_iff_isSheaf I J F.obj).1 F.property)

/-- Ambient zero-truncated local presheaves on the ordinary nerve site form the actual
ordinary category of sheaves on its homotopy category, for the corresponding topology. -/
def ordinarySheavesEquivalence
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :
    AmbientLocalSheaves I J ≌ CategoryTheory.Sheaf J (Type u) := by
  let e := ordinaryPresheafEquivalence I
  have ff₀ : (ordinaryPresheaf I).FullyFaithful := by
    rw [← ordinaryPresheafEquivalence_functor]
    exact e.fullyFaithfulFunctor
  have ff₁ : (ordinarySheavesFunctor I J ⋙ sheafToPresheaf J (Type u)).FullyFaithful :=
    (localProperty I J).fullyFaithfulι.comp ff₀
  let ff : (ordinarySheavesFunctor I J).FullyFaithful := ff₁.ofCompFaithful
  let : (ordinarySheavesFunctor I J).Full := ff.full
  let : (ordinarySheavesFunctor I J).Faithful := ff.faithful
  let : (ordinarySheavesFunctor I J).EssSurj := ⟨fun P ↦ by
    let F := e.inverse.obj P.obj
    have h : (ordinaryPresheaf I).obj F ≅ P.obj := by
      rw [← ordinaryPresheafEquivalence_functor]
      exact e.counitIso.app P.obj
    have hF : localProperty I J F := (localProperty_iff_isSheaf I J F).2
      ((Presheaf.isSheaf_of_iso_iff h).2 P.property)
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk (Presheaf.IsSheaf J (A := Type u)) h⟩⟩⟩
  let : (ordinarySheavesFunctor I J).IsEquivalence := { }
  exact (ordinarySheavesFunctor I J).asEquivalence

@[simp]
theorem ordinarySheavesEquivalence_functor
    (J : CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory) :
    (ordinarySheavesEquivalence I J).functor = ordinarySheavesFunctor I J := by
  unfold ordinarySheavesEquivalence
  rfl

/-- The Book's ordinary topology transport along an equivalence agrees with Mathlib's
induced topology. -/
theorem transportedTopology_eq_induced {A B : Type u} [Category.{u} A] [Category.{u} B]
    (e : A ≌ B) (K : CategoryTheory.GrothendieckTopology B) :
    (grothendieckTopologyEquivOfEquivalence e).symm K = e.functor.inducedTopology K := by
  ext c S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_functor S e]
  rfl

/-- The canonical equivalence of the homotopy category of the ordinary nerve with its
original ordinary category. -/
abbrev nerveOrdinaryEquivalence : (nerve I).HomotopyCategory ≌ I :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of I)))

/-- The topology on the homotopy category corresponding to the original ordinary site. -/
@[expose] def ordinaryTopologyOnHomotopy (K : CategoryTheory.GrothendieckTopology I) :
    CategoryTheory.GrothendieckTopology (nerve I).HomotopyCategory :=
  (grothendieckTopologyEquivOfEquivalence (nerveOrdinaryEquivalence I)).symm K

/-- The corresponding infinity topology is the original Book nerve-topology comparison. -/
theorem topology_ordinary (K : CategoryTheory.GrothendieckTopology I) :
    topology I (ordinaryTopologyOnHomotopy I K) = (infinityGrothendieckTopologyNerveEquiv I).symm K := rfl

/-- For the given ordinary site itself, its ambient zero-truncated local presheaves are
equivalent to the actual ordinary category of sheaves on that site. -/
def ordinarySiteEquivalence (K : CategoryTheory.GrothendieckTopology I) :
    AmbientLocalSheaves I (ordinaryTopologyOnHomotopy I K) ≌ CategoryTheory.Sheaf K (Type u) := by
  let e := nerveOrdinaryEquivalence I
  have hJ : ordinaryTopologyOnHomotopy I K = e.functor.inducedTopology K :=
    transportedTopology_eq_induced e K
  let : e.inverse.IsDenseSubsite K (ordinaryTopologyOnHomotopy I K) := by
    rw [hJ]
    exact inferInstanceAs (e.symm.functor.IsDenseSubsite K (e.symm.inverse.inducedTopology K))
  exact (ordinarySheavesEquivalence I (ordinaryTopologyOnHomotopy I K)).trans
    (e.sheafCongr (ordinaryTopologyOnHomotopy I K) K (Type u))

end

end HigherToposTheory.OrdinarySiteSheaves
