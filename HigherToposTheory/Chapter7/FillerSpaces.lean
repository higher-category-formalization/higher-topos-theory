module

public import HigherToposTheory.Chapter2.CompositionFillerSpaces
public import HigherToposTheory.Chapter7.LocalSimplicialExtensions

/-!
# Simplicial sets of fillers

Let `S` be a subcomplex of a simplicial set `D` and let `p : S ⟶ Y` be a map of simplicial sets. The
fillers of `p` form a simplicial set `fillerSpace S p`, the fiber over `p` of the restriction map of
function complexes `Y ^ D ⟶ Y ^ S`. By `fillerFamilyEquiv`, maps `K ⟶ fillerSpace S p` are maps
`D ⊗ K ⟶ Y` which restrict to `p` on `S ⊗ K`, constantly in `K`. Both are defined in
`HigherToposTheory.Chapter2.CompositionFillerSpaces`. For the horn `Λ[2, 1]` in `Δ[2]` this is the
space of composites `compositionFillerSpace p`.

* `fillerDiagram`: for a diagram `F` of simplicial sets and a compatible family of maps from `S` to
  its values, the fillers form a diagram.
* `localFillers`: the presheaf of local fillers of a map `S ⟶ G(U)`, for a presheaf `G` on a
  preorder. It is defined on the elements below `U`.
* `exists_fillerSpace_extension`: an extension problem `T ⟶ L` for fillers of `S ⟶ D` is
  an extension problem for `S × L ∪ D × T ⟶ D × L`.
* `rlp_monomorphisms_terminalFrom_fillerSpace`: if all maps to `Y` extend along
  monomorphisms, then the same holds for the space of fillers.
* `HasLocalBoundaryFillers.isLocallyConnective_localFillers`: if `G` is a presheaf on a space with
  local boundary fillers below `U`, then all maps from boundaries of simplices to sections of the
  presheaf of local fillers extend locally, for a subcomplex of a finite simplicial set. The case
  where `G` has this property on the whole space is `isLocallyConnective_localFillers`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet TopologicalSpace
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

section FillerSpace

variable {D Y Y' K L : SSet.{u}} {S : D.Subcomplex}

/-- The family of fillers of a composite is the restriction of the family. -/
theorem fillerFamilyEquiv_comp {p : (S : SSet.{u}) ⟶ Y} (j : K ⟶ L) (a : L ⟶ fillerSpace S p) :
    (fillerFamilyEquiv S p (j ≫ a)).1 = D ◁ j ≫ (fillerFamilyEquiv S p a).1 := by
  change uncurry ((j ≫ a) ≫ _) = _ ≫ uncurry (a ≫ _)
  rw [Category.assoc, uncurry_natural_left]

/-- A map `r : Y ⟶ Y'` sends fillers of `p` to fillers of `p ≫ r`. -/
def fillerSpaceMap {p : (S : SSet.{u}) ⟶ Y} {p' : (S : SSet.{u}) ⟶ Y'} (r : Y ⟶ Y')
    (h : p ≫ r = p') : fillerSpace S p ⟶ fillerSpace S p' :=
  (fillerFamilyEquiv S p').symm ⟨(fillerFamilyEquiv S p (𝟙 _)).1 ≫ r, by
    rw [← Category.assoc, (fillerFamilyEquiv S p (𝟙 _)).2, Category.assoc, h]⟩

/-- On families of fillers, `fillerSpaceMap` is composition. -/
theorem fillerFamilyEquiv_comp_fillerSpaceMap {p : (S : SSet.{u}) ⟶ Y}
    {p' : (S : SSet.{u}) ⟶ Y'} (r : Y ⟶ Y') (h : p ≫ r = p') (a : K ⟶ fillerSpace S p) :
    (fillerFamilyEquiv S p' (a ≫ fillerSpaceMap r h)).1 = (fillerFamilyEquiv S p a).1 ≫ r := by
  rw [fillerFamilyEquiv_comp, fillerSpaceMap, Equiv.apply_symm_apply, ← Category.assoc,
    ← fillerFamilyEquiv_comp, Category.comp_id]

/-- **Extension problems for fillers.** Let `r : Y ⟶ Y'`. A family of fillers in `Y` over `T ⊆ L`
gives a map to `Y` from the union of `D × T` and `S × L` in `D × L`. If its composite with `r`
extends to `D × L`, then the induced family of fillers in `Y'` extends to `L`. -/
theorem exists_fillerSpace_extension {p : (S : SSet.{u}) ⟶ Y} (T : L.Subcomplex)
    (a : (T : SSet.{u}) ⟶ fillerSpace S p) :
    ∃ ψ : (S.unionProd T : SSet.{u}) ⟶ Y,
      ∀ {Y' : SSet.{u}} {p' : (S : SSet.{u}) ⟶ Y'} (r : Y ⟶ Y') (h : p ≫ r = p'),
      (∃ χ : D ⊗ L ⟶ Y', (S.unionProd T).ι ≫ χ = ψ ≫ r) →
        ∃ b : L ⟶ fillerSpace S p', T.ι ≫ b = a ≫ fillerSpaceMap r h := by
  have hP := Subcomplex.unionProd.isPushout S T
  have w : S.ι ▷ (T : SSet.{u}) ≫ (fillerFamilyEquiv S p a).1 =
      (S : SSet.{u}) ◁ T.ι ≫ fst (S : SSet.{u}) L ≫ p := by
    rw [(fillerFamilyEquiv S p a).2, whiskerLeft_fst_assoc]
  refine ⟨hP.desc _ _ w, fun {_ p'} r h ⟨χ, hχ⟩ ↦ ⟨(fillerFamilyEquiv S p').symm ⟨χ, ?_⟩, ?_⟩⟩
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hχ, hP.inr_desc_assoc, Category.assoc, h]
  · apply (fillerFamilyEquiv S p').injective
    apply Subtype.ext
    rw [fillerFamilyEquiv_comp, Equiv.apply_symm_apply, fillerFamilyEquiv_comp_fillerSpaceMap,
      ← Subcomplex.unionProd.ι₁_ι, Category.assoc, hχ, hP.inl_desc_assoc]

/-- If all maps to `Y` extend along monomorphisms, then so do all maps to a space of fillers
in `Y`. -/
theorem rlp_monomorphisms_terminalFrom_fillerSpace
    (hY : (monomorphisms SSet.{u}).rlp (terminal.from Y)) (p : (S : SSet.{u}) ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (terminal.from (fillerSpace S p)) := by
  rw [SSet.rlp_monomorphisms]
  intro A B j hi
  obtain ⟨k⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_fillerSpace_extension (SSet.boundary.{u} k) a
  have sq' : CommSq ψ (S.unionProd (SSet.boundary.{u} k)).ι (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hY _ (monomorphisms.infer_property _)).sq_hasLift sq').exists_lift
  obtain ⟨c, hc⟩ := hψ (𝟙 _) (Category.comp_id p) ⟨l.l, by rw [l.fac_left, Category.comp_id]⟩
  refine ⟨⟨c, hc.trans ?_, terminal.hom_ext _ _⟩⟩
  apply (fillerFamilyEquiv S p).injective
  apply Subtype.ext
  rw [fillerFamilyEquiv_comp_fillerSpaceMap, Category.comp_id]

end FillerSpace

section Diagram

variable {J : Type u} [Category.{v} J] {D : SSet.{u}} {S : D.Subcomplex}

/-- **The diagram of fillers.** For a diagram `F` of simplicial sets and maps `p V : S ⟶ F(V)`
compatible with the maps of the diagram, the spaces of fillers of the maps `p V` form a diagram. -/
@[expose] def fillerDiagram (F : J ⥤ SSet.{u}) (p : (Functor.const J).obj (S : SSet.{u}) ⟶ F) :
    J ⥤ SSet.{u} where
  obj V := fillerSpace S (p.app V)
  map {V W} f := fillerSpaceMap (F.map f) ((p.naturality f).symm.trans (Category.id_comp _))
  map_id V := by
    apply (fillerFamilyEquiv S _).injective
    apply Subtype.ext
    rw [← Category.id_comp (fillerSpaceMap _ _), fillerFamilyEquiv_comp_fillerSpaceMap, F.map_id,
      Category.comp_id]
  map_comp f g := by
    apply (fillerFamilyEquiv S _).injective
    apply Subtype.ext
    rw [fillerFamilyEquiv_comp_fillerSpaceMap, ← Category.id_comp (fillerSpaceMap _ _),
      fillerFamilyEquiv_comp_fillerSpaceMap, ← Category.id_comp (fillerSpaceMap _ _),
      fillerFamilyEquiv_comp_fillerSpaceMap, F.map_comp, Category.assoc]

/-- **Local fillers.** Let `G` be a presheaf of simplicial sets on a preorder `B` and let
`g : S ⟶ G(U)`. The presheaf of local fillers of `g` is defined on the elements `V ≤ U`. Its value
at `V` is the space of maps `D ⟶ G(V)` which restrict to `g` on `S`. -/
@[expose] def localFillers {B : Type u} [Preorder B] (G : Bᵒᵖ ⥤ SSet.{u}) {U : B}
    (g : (S : SSet.{u}) ⟶ G.obj (op U)) : (Set.Iic U)ᵒᵖ ⥤ SSet.{u} :=
  fillerDiagram ((Subtype.mono_coe (· ∈ Set.Iic U)).functor.op ⋙ G)
    { app V := g ≫ G.map (homOfLE V.unop.2).op
      naturality V W f := by
        refine (Category.id_comp _).trans ?_
        change g ≫ G.map _ = (g ≫ G.map _) ≫ G.map _
        rw [Category.assoc, ← G.map_comp]
        rfl }

variable {B : Type u} [Preorder B] (G : Bᵒᵖ ⥤ SSet.{u}) {U : B}
  (g : (S : SSet.{u}) ⟶ G.obj (op U))

/-- The value of the presheaf of local fillers at `V ≤ U`. -/
theorem localFillers_obj (V : (Set.Iic U)ᵒᵖ) : (localFillers G g).obj V =
    fillerSpace S (g ≫ G.map (homOfLE V.unop.2).op) := rfl

/-- The restrictions of `g` to the elements `W ≤ V ≤ U` are compatible. -/
theorem comp_map_homOfLE_comp_map {V W : Set.Iic U} (h : W ≤ V) :
    (g ≫ G.map (homOfLE V.2).op) ≫ G.map (homOfLE (show W.1 ≤ V.1 from h)).op =
      g ≫ G.map (homOfLE W.2).op := by
  rw [Category.assoc, ← G.map_comp]
  rfl

/-- The restriction maps of the presheaf of local fillers are given by those of `G`. -/
theorem localFillers_map {V W : (Set.Iic U)ᵒᵖ} (f : V ⟶ W) : (localFillers G g).map f =
    fillerSpaceMap (G.map (homOfLE (leOfHom f.unop)).op)
      (comp_map_homOfLE_comp_map G g (leOfHom f.unop)) := rfl

variable {G g} {N : (Set.Iic U)ᵒᵖ ⥤ SSet.{u}} (η : N ⟶ localFillers G g)

/-- The families of maps `D ⟶ G(V)` parametrized by `N(V)` which a map `η` from `N` to the presheaf
of local fillers of `g` consists of. -/
def localFillersFamily (V : Set.Iic U) : D ⊗ N.obj (op V) ⟶ G.obj (op V.1) :=
  (fillerFamilyEquiv S (g ≫ G.map (homOfLE V.2).op) (η.app (op V))).1

/-- On `S` the families are given by the restrictions of `g`. -/
theorem localFillersFamily_boundary (V : Set.Iic U) :
    S.ι ▷ N.obj (op V) ≫ localFillersFamily η V =
      fst (S : SSet.{u}) (N.obj (op V)) ≫ g ≫ G.map (homOfLE V.2).op :=
  (fillerFamilyEquiv S (g ≫ G.map (homOfLE V.2).op) (η.app (op V))).2

/-- The families are compatible with restriction. -/
theorem localFillersFamily_naturality {V W : Set.Iic U} (h : W ≤ V) :
    D ◁ N.map (homOfLE h).op ≫ localFillersFamily η W =
      localFillersFamily η V ≫ G.map (homOfLE (show W.1 ≤ V.1 from h)).op :=
  (fillerFamilyEquiv_comp (N.map (homOfLE h).op) (η.app (op W))).symm.trans
    ((congrArg (fun a ↦ (fillerFamilyEquiv S (g ≫ G.map (homOfLE W.2).op) a).1)
      (η.naturality (homOfLE h).op)).trans (fillerFamilyEquiv_comp_fillerSpaceMap _
        (comp_map_homOfLE_comp_map G g h) (η.app (op V))))

end Diagram

section Space

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- The open subset of the subspace `U` given by an open subset of `X` contained in `U`. -/
def openOfIic {U : Opens X} (V : Set.Iic U) : Opens U :=
  ⟨Subtype.val ⁻¹' (V.1 : Set X), V.1.isOpen.preimage continuous_subtype_val⟩

@[simp]
theorem mem_openOfIic {U : Opens X} (V : Set.Iic U) (x : U) : x ∈ openOfIic V ↔ x.1 ∈ V.1 :=
  Iff.rfl

/-- The open subsets of `X` contained in `U` form a basis of the subspace `U` in the sense of
`IsRefinableOpenBasis`. -/
theorem isRefinableOpenBasis_openOfIic (U : Opens X) :
    IsRefinableOpenBasis (Set.Iic U) (openOfIic (U := U)) where
  le_iff V W := ⟨fun h _ hx ↦ h hx, fun h x hx ↦ h (show (⟨x, V.2 hx⟩ : U) ∈ openOfIic V from hx)⟩
  toOpen_bot := rfl
  toOpen_top := Set.eq_univ_of_forall fun x ↦ x.2
  toOpen_inf _ _ := rfl
  refine_cover α V hV hcov := by
    choose V' hV' h using fun a ↦ isOpen_induced_iff.1 (hV a)
    let W (a : α) : Set.Iic U := ⟨(⟨V' a, hV' a⟩ : Opens X) ⊓ U, inf_le_right (b := U)⟩
    have h' (a : α) : (openOfIic (W a) : Set U) = V a := by
      rw [← h a]
      ext x
      exact and_iff_left x.2
    exact ⟨W, by simp_rw [h', hcov], fun a ↦ (h' a).le⟩

/-- **Local fillers can be filled locally.** Let `G` be a presheaf of simplicial sets on `X`
with local boundary fillers below `U`. Let `S` be a subcomplex of a finite simplicial set `D`. Then
all maps from boundaries of simplices to sections of the presheaf of local fillers of a map
`g : S ⟶ G(U)` extend locally to the simplex. -/
theorem HasLocalBoundaryFillers.isLocallyConnective_localFillers {U : Opens X}
    (hG : HasLocalBoundaryFillers G U) {D : SSet.{u}} [D.Finite] {S : D.Subcomplex}
    (g : (S : SSet.{u}) ⟶ G.obj (op U)) (n : ℕ) :
    IsLocallyConnective openOfIic (localFillers G g) n := by
  intro V k _ a
  have hp {W : Opens X} (hW : W ≤ V.1) :=
    comp_map_homOfLE_comp_map G g (V := V) (W := ⟨W, hW.trans V.2⟩) hW
  have key (x : V.1) : ∃ (W : Opens X) (hW : W ≤ V.1), x.1 ∈ W ∧
      ∃ b : (Δ[k] : SSet.{u}) ⟶ fillerSpace S (g ≫ G.map (homOfLE (hW.trans V.2)).op),
        (SSet.boundary.{u} k).ι ≫ b = a ≫ fillerSpaceMap (G.map (homOfLE hW).op) (hp hW) := by
    obtain ⟨ψ, hψ⟩ := exists_fillerSpace_extension.{u}
      (p := g ≫ G.map (homOfLE V.2).op) (SSet.boundary.{u} k) a
    obtain ⟨W, hW, hxW, χ, hχ⟩ :=
      (hG.mono V.2).exists_local_extension (S.unionProd (SSet.boundary.{u} k)).ι ψ x.2
    exact ⟨W, hW, hxW, hψ _ (hp hW) ⟨χ, hχ⟩⟩
  choose W hW hxW b hb using key
  exact ⟨V.1, fun x ↦ ⟨W x, (hW x).trans V.2⟩, hW,
    fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x.1, hx⟩, hxW ⟨x.1, hx⟩⟩, fun x ↦ ⟨b x, hb x⟩⟩

/-- Let `G` be a presheaf of simplicial sets on `X` such that all maps from boundaries of simplices
to sections of `G` extend locally to the simplex. Let `S` be a subcomplex of a finite simplicial set
`D`. Then the presheaf of local fillers of a map `g : S ⟶ G(U)` has the same property on the
subspace `U`. -/
theorem isLocallyConnective_localFillers (hG : ∀ n, IsLocallyConnective id G n) {D : SSet.{u}}
    [D.Finite] {S : D.Subcomplex} {U : Opens X} (g : (S : SSet.{u}) ⟶ G.obj (op U)) (n : ℕ) :
    IsLocallyConnective openOfIic (localFillers G g) n :=
  (hasLocalBoundaryFillers_of_isLocallyConnective hG U).isLocallyConnective_localFillers g n

end Space

end

end HigherToposTheory
