module

public import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter7.HomotopyGroupFunctors
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
public import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SlicePullbackFunctors
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# The homotopy group functor to commutative group objects

This is clause (3) of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (April 9, 2017,
printed p. 728) as a statement about the functor `πₙ₊₂`. Let `X` be an ∞-topos and `n ≥ 0`. The
functor `πₙ₊₂` on `EM_{n+2}(X)` takes `v : 1 ⟶ x` to the pullback `v^* πₙ₊₂(x)` of the homotopy
group of [Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676). This
pullback is formed in `Fun(EM_{n+2}(X), X)`, for the object `x` given by `(1 ⟶ x) ↦ x`. We prove that `πₙ₊₂`
lifts to an equivalence from `EM_{n+2}(X)` to the nerve of `CommGrp(Disc X)`, and that the group
structure of its value at `v` is the pullback of the group structure of `πₙ₊₂(x)`, whose
multiplication is induced by the comultiplication of the sphere.

`HigherToposTheory.Chapter7.HomotopyGroupCommGrp` compares the values of `πₙ₊₂` with those of the
equivalence `eilenbergMacLaneToCommGrp` for each `v` separately, and naturally only before the
truncation `x ^ Sⁿ⁺² ⟶ πₙ₊₂(x)`. Here the comparison is natural after the truncation.

- `IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural`: the result just described. The
  functor `F` to the nerve of `CommGrp(Disc X)` has the functor `πₙ₊₂` as its underlying functor,
  strictly, and it is homotopic to `eilenbergMacLaneToCommGrp`.
- `exists_natIso_eilenbergMacLane_homotopyGroup`: a natural isomorphism from the functor to
  `CommGrp(Disc C)` given by `eilenbergMacLaneToCommGrp` to the functor `v ↦ v^* πₙ₊₂(x)`. Its value
  at every `v` is a homomorphism.
- `exists_commGrpFunctor_homotopyGroup`: the resulting functor to the nerve of `CommGrp(Disc C)`.
- `IsInducedByComultiplication`: the multiplication of a group object over `x` which is a quotient
  of `x ^ Sⁿ⁺¹` is the one induced by the comultiplication of the sphere.
- `SlicePullback.nonempty_fibreFunctorAt_iso`: the value at `z` of a pullback of slices of
  `Fun(Z, C)` is the pullback of the values.

## The argument

Let `m₀` be the functor `v ↦ v^*(x ^ Sⁿ⁺²)` and `m` the functor `v ↦ v^* πₙ₊₂(x)`. The pullback of
the truncation is a morphism `m₀ ⟶ m` in `Fun(EM_{n+2}(X), X)`. At every `v` it is a `0`-truncation,
and `v^*(x ^ Sⁿ⁺²) = Ωⁿ⁺² x` is discrete because `x` is `(n+2)`-truncated. So `m₀ ⟶ m` is a natural
isomorphism, and we compose it with the isomorphism of
`exists_natIso_eilenbergMacLaneCommGrpFunctor`.
The category `CommGrp(Disc X)` is an ordinary category, so functors to its nerve are the same as
functors from the homotopy category, and nothing is lost there.

The group structure on `πₙ₊₂(x)` is given at each `v`, on the value `t(v)` of the homotopy group `t`
of the object `x` of `Fun(EM_{n+2}(X), X)`. The values of the pullback in `Fun(EM_{n+2}(X), X)` are
identified with the pullbacks of the values `t(v)` by any natural isomorphism `θ` between the two
functors on the slice.

The case `n = 1`, clause (2), is not treated.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Transport of group structures -/

section TransportStructure

private theorem isCommMonObj_ofIso {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    [BraidedCategory D] {M N : D} [MonObj M] [IsCommMonObj M] (e : M ≅ N) :
    letI := MonObj.ofIso e
    IsCommMonObj N := by
  let _ := MonObj.ofIso e
  refine ⟨?_⟩
  change (β_ N N).hom ≫ (e.inv ⊗ₘ e.inv) ≫ μ[M] ≫ e.hom = (e.inv ⊗ₘ e.inv) ≫ μ[M] ≫ e.hom
  rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm_assoc]

/-- **Transport of structure along a natural isomorphism.** Let `T` be a functor to commutative
group objects and `A` a natural isomorphism from its underlying functor to `U`. Then `U` lifts to a
functor `T'` to commutative group objects, equal to `U` after forgetting the structure, such that
`A` is an isomorphism `T ≅ T'`. -/
private theorem exists_commGrpFunctor_of_iso {K D : Type*} [Category* K] [Category* D]
    [CartesianMonoidalCategory D] [BraidedCategory D] {T : K ⥤ CommGrp D} {U : K ⥤ D}
    (A : T ⋙ CommGrp.forget D ≅ U) :
    ∃ (T' : K ⥤ CommGrp D) (B : T ≅ T') (h : T' ⋙ CommGrp.forget D = U),
      ∀ z, (B.hom.app z).hom.hom.hom ≫ eqToHom (Functor.congr_obj h z) = A.hom.app z := by
  let a (z : K) : (T.obj z).X ≅ U.obj z := A.app z
  let G (z : K) : GrpObj (U.obj z) := .ofIso (a z)
  have hA (z : K) : letI := G z; IsMonHom (a z).hom := isMonHom_ofIso (a z)
  have hG (z : K) : letI := G z; IsCommMonObj (U.obj z) := isCommMonObj_ofIso (a z)
  let c (z : K) : CommGrp D := @CommGrp.mk D _ _ _ (U.obj z) (G z) (hG z)
  let β (z : K) : T.obj z ≅ c z :=
    letI := G z
    CommGrp.mkIso (H := c z) (a z) (hA z).one_hom (hA z).mul_hom
  let T' : K ⥤ CommGrp D :=
    { obj := c
      map f := (β _).inv ≫ T.map f ≫ (β _).hom
      map_id z := by rw [T.map_id, Category.id_comp, Iso.inv_hom_id]
      map_comp f g := by
        rw [T.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc] }
  have hmap {z w : K} (f : z ⟶ w) : (T' ⋙ CommGrp.forget D).map f = U.map f := by
    change (A.app z).inv ≫ (T.map f).hom.hom.hom ≫ (A.app w).hom = U.map f
    rw [Iso.inv_comp_eq]
    exact A.hom.naturality f
  have hT' : T' ⋙ CommGrp.forget D = U :=
    CategoryTheory.Functor.ext (fun z ↦ Eq.refl (U.obj z)) fun z w f ↦
      (hmap f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨T', NatIso.ofComponents β fun f ↦ ?_, hT', fun z ↦ ?_⟩
  · exact (Iso.hom_inv_id_assoc _ _).symm
  · exact Category.comp_id (A.hom.app z)

end TransportStructure

/-! ### Values of morphisms of slices -/

section Fibre

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- Let `a` be an object of the slice of `Fun(Z, C)` over `g`, a natural transformation from some
functor to `g`. This is its value at `z`, an object of the slice of `C` over `g(z)`. -/
abbrev sliceValueAt (z : Z _⦋0⦌) {g : ((ihom Z).obj C) _⦋0⦌}
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌) :
    (simplicialOvercategory
      (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (pointSliceMap (evalAtVertex z C) g).app (op ⦋0⦌) a

/-- The value at `z` of a morphism `τ : g ^ S ⟶ t` over `g`, as a morphism `g(z) ^ S ⟶ t(z)`. -/
abbrev cotensorEdgeAt (z : Z _⦋0⦌) {g : ((ihom Z).obj C) _⦋0⦌} {S : SSet.{u}} {k : S _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom Z).obj C}
    {hq : simplicialJoinInr _ _ ≫ q = SSet.const g}
    {t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq k) t)
    (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C =
      SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g)) :
    Edge (cotensorEvaluation _ hq' k) (sliceValueAt z t) :=
  (τ.map (pointSliceMap (evalAtVertex z C) g)).ofEq
    (pointSliceMap_cotensorEvaluation _ hq hq' k) rfl

/-- The value at `z` of a point `b : id_g ⟶ t`, as a point `id_{g(z)} ⟶ t(z)`. -/
abbrev slicePointAt (z : Z _⦋0⦌) {g : ((ihom Z).obj C) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id g)) t) :
    Edge (overcategoryVertex (Edge.id ((evalAtVertex z C).app (op ⦋0⦌) g))) (sliceValueAt z t) :=
  (b.map (pointSliceMap (evalAtVertex z C) g)).ofEq ((pointSliceMap_overcategoryVertex _ _).trans
    (congrArg overcategoryVertex (Edge.map_id g _))) rfl

/-- Let `P` and `P'` be the pullbacks along `e : s ⟶ g` and along a morphism to `g(z)`. A natural
isomorphism `θ` from the value at `z` of the first to the second is compatible with the group
structures of `g ^ Sⁿ⁺¹` and `g(z) ^ Sⁿ⁺¹`. -/
private theorem isMonHom_fibreAt_natIso
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    [(P.fibreFunctorAt z).Monoidal]
    (hqF : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C =
      SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g))
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    (θ : P.fibreFunctorAt z ≅
      mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor) :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hqF hlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation _ hqF (boundaryLastVertex (n + 1))))
    IsMonHom (θ.hom.app
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≫
      P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation _ hq hqF (boundaryLastVertex (n + 1)))))) := by
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let Φ := mapHomotopyCategory (pointSliceMap F g)
  let ε : Φ.obj W ≅ W₁ := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  let i₁ : (P.fibreFunctorAt z).obj W ≅ P'.fibreFunctor.obj W₁ :=
    θ.app W ≪≫ P'.fibreFunctor.mapIso ε
  refine isMonHom_of_map_fst_mul_snd (P.fibreFunctorAt z) i₁ ?_
  have key (f : W ⊗ W ⟶ W) : (P.fibreFunctorAt z).map f ≫ i₁.hom =
      θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map (Φ.map f ≫ ε.hom) := by
    change _ ≫ θ.hom.app W ≫ _ = _
    rw [← Category.assoc, θ.hom.naturality, Category.assoc, Functor.map_comp]
    rfl
  rw [key, key, key, ← MonObj.comp_mul, ← Functor.map_mul]
  exact congrArg (fun f ↦ θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map f)
    (map_mul_cotensorEvaluation F hq hlim hqF hlim' (fst W W) (snd W W))

end Fibre

/-! ### Natural isomorphisms from morphisms of functors -/

section Transformation

private theorem conj_eqToHom {D : Type*} [Category* D] {x y a b x' y' a' b' : D} (hx : x = a)
    (hy : y = b) (hx' : x' = a') (hy' : y' = b') {f : x ⟶ y} {f' : x' ⟶ y'} {e : a ⟶ a'}
    {e' : b ⟶ b'} (h : e ≫ eqToHom hx'.symm ≫ f' ≫ eqToHom hy' =
      (eqToHom hx.symm ≫ f ≫ eqToHom hy) ≫ e') :
    f ≫ eqToHom hy ≫ e' ≫ eqToHom hy'.symm =
      (eqToHom hx ≫ e ≫ eqToHom hx'.symm) ≫ f' := by
  subst hx hy hx' hy'
  simpa using h.symm

private theorem comp_eqToHom_comp_eqToHom {D : Type*} [Category* D] {x a a' x' : D} (h : x = a)
    (h' : x' = a') (e : a ⟶ a') :
    (eqToHom h ≫ e ≫ eqToHom h'.symm) ≫ eqToHom h' = eqToHom h ≫ e := by
  simp

private theorem comp_comp_eq {D : Type*} [Category* D] {x y y' v v' w : D} {b : y ⟶ y'}
    {e : y' ⟶ v'} {e₀ : y ⟶ v} {p : v ⟶ v'} (h : b ≫ e = e₀ ≫ p) (a : x ⟶ y) (c : v' ⟶ w) :
    (a ≫ b) ≫ e ≫ c = (a ≫ e₀) ≫ p ≫ c := by
  rw [Category.assoc, reassoc_of% h, Category.assoc]

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- An object which is isomorphic to a discrete object is discrete. -/
private theorem isTruncatedObject_of_iso_discrete' (D : discreteObjectsCategory C) {a : C _⦋0⦌}
    (i : (discreteObjectsInclusion C).obj D ≅ HomotopyCategory.mk a) : IsTruncatedObject 0 a := by
  induction D using HomotopyCategory.rec with | mk d => ?_
  exact (isTruncatedObject_iff_of_iso i 0).1 ((mem_fullSubcategory_obj_zero _ _).1 d.property)

/-- **Pointwise isomorphisms.** Let `m` and `m'` be functors `Z ⟶ C`, and `ε : m ⟶ m'` a morphism
of `Fun(Z, C)` whose values are equivalences. The values are the components of a natural isomorphism
of functors on homotopy categories. -/
private theorem exists_natIso_of_edge [Z.Quasicategory] {v v' : ((ihom Z).obj C) _⦋0⦌}
    (ε : Edge v v')
    (hε : ∀ z : Z _⦋0⦌, IsIso (homMk (ε.map (evalAtVertex z C)))) (m m' : Z ⟶ C)
    (hm : functionSpaceVertexEquiv Z C m = v) (hm' : functionSpaceVertexEquiv Z C m' = v') :
    ∃ B : mapHomotopyCategory m ≅ mapHomotopyCategory m', ∀ (z : Z _⦋0⦌)
      (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) = HomotopyCategory.mk _)
      (h' : (mapHomotopyCategory m').obj (HomotopyCategory.mk z) = HomotopyCategory.mk _),
      B.hom.app (HomotopyCategory.mk z) ≫ eqToHom h' =
        eqToHom h ≫ homMk (ε.map (evalAtVertex z C)) := by
  have hz (z : Z _⦋0⦌) : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) =
      HomotopyCategory.mk ((evalAtVertex z C).app (op ⦋0⦌) v) :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m z).symm).trans (congrArg _ hm))
  have hz' (z : Z _⦋0⦌) : (mapHomotopyCategory m').obj (HomotopyCategory.mk z) =
      HomotopyCategory.mk ((evalAtVertex z C).app (op ⦋0⦌) v') :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m' z).symm).trans (congrArg _ hm'))
  let β (z : Z.HomotopyCategory) : (mapHomotopyCategory m).obj z ≅ (mapHomotopyCategory m').obj z :=
    eqToIso (hz (HomotopyCategory.objEquiv z)) ≪≫
      @asIso _ _ _ _ _ (hε (HomotopyCategory.objEquiv z)) ≪≫
        eqToIso (hz' (HomotopyCategory.objEquiv z)).symm
  refine ⟨NatIso.ofComponents β ?_, fun z h h' ↦ ?_⟩
  · intro z w f
    induction z using HomotopyCategory.rec with | mk z => ?_
    induction w using HomotopyCategory.rec with | mk w => ?_
    obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq f
    obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := C) f
    have h₁ := hσ m v hm
    have h₂ := hσ m' v' hm'
    have h₃ : homMk (ε.map (evalAtVertex z C)) ≫ σ.app (HomotopyCategory.mk v') =
        σ.app (HomotopyCategory.mk v) ≫ homMk (ε.map (evalAtVertex w C)) :=
      σ.naturality (homMk ε)
    rw [h₁, h₂] at h₃
    change homMk (f.map m) ≫ eqToHom (hz w) ≫ homMk (ε.map (evalAtVertex w C)) ≫
      eqToHom (hz' w).symm = (eqToHom (hz z) ≫ homMk (ε.map (evalAtVertex z C)) ≫
        eqToHom (hz' z).symm) ≫ homMk (f.map m')
    exact conj_eqToHom (hz z) (hz w) (hz' z) (hz' w) h₃
  · change (eqToHom (hz z) ≫ homMk (ε.map (evalAtVertex z C)) ≫ eqToHom (hz' z).symm) ≫
      eqToHom h' = _
    exact comp_eqToHom_comp_eqToHom h h' _

private theorem map_comp_eqToHom {D E : Type*} [Category* D] [Category* E] (I : D ⥤ E)
    {x y y' : D} {b : x ⟶ y} {h : y = y'} {a' : x ⟶ y'} (H : b ≫ eqToHom h = a') {w : E}
    {a : I.obj x ⟶ I.obj y'} (ha : I.map a' = a) (h₁ : I.obj y = w) (h₂ : I.obj y' = w) :
    I.map b ≫ eqToHom h₁ = a ≫ eqToHom h₂ := by
  subst H ha h h₂
  simp

private theorem comp_eq_of_inv {D : Type*} [Category* D] {x y v w : D} {i : x ⟶ y} {j : y ⟶ x}
    (hj : j ≫ i = 𝟙 y) {e : y ⟶ v} {v' : D} {a : x ⟶ v'} {e₁ : v' ⟶ v}
    (h : i ≫ e = a ≫ e₁) (c : v ⟶ w) : e ≫ c = j ≫ a ≫ e₁ ≫ c := by
  rw [← reassoc_of% h, reassoc_of% hj]

end Transformation

/-! ### The natural isomorphism -/

private theorem eqToHom_comp_homMk_ofEq {D : SSet.{u}} [D.Quasicategory] {a a' b : D _⦋0⦌}
    (f : Edge a b) (h : a = a') (h' : HomotopyCategory.mk a = HomotopyCategory.mk a') :
    eqToHom h' ≫ homMk (f.ofEq h rfl) = homMk f := by
  subst h
  exact Category.id_comp _

section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [BraidedCategory (discreteObjectsCategory C)] [CartesianMonoidalCategory C.HomotopyCategory]
  (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)

/-- The functor `(1 ⟶ x) ↦ x` on the Eilenberg-MacLane objects of degree `n`, as an object of
`Fun(EM_n(C), C)`. -/
abbrev eilenbergMacLaneTargetVertex (C : SSet.{u}) (n : ℕ) :
    ((ihom (eilenbergMacLaneObjects C n : SSet.{u})).obj C) _⦋0⦌ :=
  functionSpaceVertexEquiv _ C (Subcomplex.homOfLE
    (eilenbergMacLaneObjects_le_pointedObjects (C := C) n) ≫ pointedObjectsTarget C)

/-- **The homotopy group `πₙ₊₂`, naturally.** Let `x` be the functor `(1 ⟶ x) ↦ x` on `EM_{n+2}(C)`,
an object of `Fun(EM_{n+2}(C), C)`. Let `τ : x ^ Sⁿ⁺² ⟶ t` be a morphism over `x` whose values are
`1`-connective, where the values of `t ⟶ x` are `0`-truncated. So `t` is `πₙ₊₂(x)`. Let `m` be the
functor `v ↦ v^* t` which underlies the pullback of `t` along the base points `1 ⟶ x`. Then the
functor to `CommGrp(Disc C)` of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) is naturally
isomorphic to `m`. The value of the isomorphism at every `z` is a homomorphism, for the group
structure of `t(z)` for which `τ(z)` is a homomorphism. Here `m(z)` is identified with the pullback
of `t(z)` by any natural isomorphism `θ` as in `SlicePullback.nonempty_fibreFunctorAt_iso`. -/
theorem exists_natIso_eilenbergMacLane_homotopyGroup [(discreteObjectsInclusion C).Monoidal]
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) (n + 2)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
    (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)) :
      (Δ[0] : SSet.{u}) ⟶ (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct _ t).map (evalAtVertex z C)))
    (m : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶ C)
    (hm : functionSpaceVertexEquiv _ C m =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
    ∃ A : eilenbergMacLaneCommGrpFunctor hC hEffective n ⋙ CommGrp.forget _ ⋙
        discreteObjectsInclusion C ≅ mapHomotopyCategory m,
      ∀ (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2))) :
            (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
        {s' : C _⦋0⦌}
        {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2)))}
        (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
        [P'.fibreFunctor.Monoidal]
        (θ : P.fibreFunctorAt z ≅
          mapHomotopyCategory (pointSliceMap (evalAtVertex z C) _) ⋙ P'.fibreFunctor)
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
        [GrpObj (HomotopyCategory.mk (sliceValueAt z t))]
        (_ : letI := sphereEvaluationGrpObj hq' hlim'
          IsMonHom (homMk (cotensorEdgeAt z τ hq')))
        (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI := (discreteObjectsInclusion C).monObjObj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X)
          (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  let g : ((ihom Z).obj C) _⦋0⦌ := eilenbergMacLaneTargetVertex C (n + 2)
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := isFinal_basePointEdge_source G
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC') g
  have := hprod.hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hC' hs P z
  let _ (z : Z _⦋0⦌) : (P.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let _ := sphereEvaluationGrpObj hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))
  obtain ⟨m₀, hm₀⟩ := (functionSpaceVertexEquiv Z C).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
      (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))))
  obtain ⟨A₀, hA₀⟩ := exists_natIso_eilenbergMacLaneCommGrpFunctor hC hEffective n P
    hq hlim m₀ hm₀
  have hz₀ (z : Z _⦋0⦌) : (mapHomotopyCategory m₀).obj (HomotopyCategory.mk z) =
      (P.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm).trans (congrArg _ hm₀))
  -- The pullback of the truncation is an equivalence at every vertex.
  have hiso (z : Z _⦋0⦌) : IsIso (homMk ((P.arrow τ).map (evalAtVertex z C))) := by
    have hsq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hs : IsPullbackSquare s) :=
      SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
    have hs' : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
    have hl := (hsq (P.isPullbackSquare_objectSquare t)).isPullbackObject
      ((P.isSquareWithSides_objectSquare t).map' (evalAtVertex z C))
    refine isIso_homMk_of_isLocalizationMorphism_zero
      (hC.isLocalizationMorphism_of_isPullbackObject hs' hl (ht z) (hτ z)
        (hsq ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)))
        ((P.isSquareWithSides_morphismSquare τ).swapSelfProduct.map' (evalAtVertex z C))
        (Iso.refl _) (Category.id_comp _).symm) ?_
    exact isTruncatedObject_of_iso_discrete' _ (A₀.app (HomotopyCategory.mk z) ≪≫ eqToIso (hz₀ z))
  obtain ⟨B, hB⟩ := exists_natIso_of_edge (P.arrow τ) hiso m₀ m hm₀ hm
  refine ⟨A₀ ≪≫ B, fun z _ s' e' P' _ θ hq' hlim' _ hG h ↦ ?_⟩
  let _ := sphereEvaluationGrpObj hq' hlim'
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := (discreteObjectsInclusion C).monObjObj
    ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) g).app (op ⦋0⦌) t))
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation _ hq' (boundaryLastVertex (n + 1 + 1))))
  have h₁ := hA₀ z (hz₀ z)
  have h₂ := isMonHom_fibreAt_natIso P hq hlim z hq' hlim' P' θ
  have h₃ := hG
  have h₄ : IsMonHom (P'.fibreFunctor.map (homMk (cotensorEdgeAt z τ hq'))) :=
    inferInstance
  have key := isMonHom_comp h₁ (isMonHom_comp h₂ h₄)
  have h₅ : P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation (evalAtVertex z C) hq hq'
          (boundaryLastVertex (n + 1 + 1))))) ≫
      P'.fibreFunctor.map (homMk (cotensorEdgeAt z τ hq')) =
      P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← Functor.map_comp, eqToHom_comp_homMk_ofEq]
  have h₆ : (P.fibreFunctorAt z).map (homMk τ) ≫ θ.hom.app (HomotopyCategory.mk t) =
      θ.hom.app W ≫ P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) :=
    θ.hom.naturality (homMk τ)
  have h₇ : B.hom.app (HomotopyCategory.mk z) ≫ eqToHom h =
      eqToHom (hz₀ z) ≫ (P.fibreFunctorAt z).map (homMk τ) := hB z (hz₀ z) h
  have h₈ : (A₀ ≪≫ B).hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫
      θ.hom.app (HomotopyCategory.mk t) = (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫
        θ.hom.app W ≫
          P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← h₆]
    exact comp_comp_eq h₇ _ _
  have h₉ := h₈.trans (congrArg (fun f ↦ (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫ f)
    ((congrArg (θ.hom.app W ≫ ·) h₅.symm).trans (Category.assoc _ _ _).symm))
  exact h₉ ▸ key

/-- **The functor `πₙ₊₂` to commutative group objects.** In the situation of
`exists_natIso_eilenbergMacLane_homotopyGroup`, let `D` be the functor `v ↦ v^* t`, with values in
the discrete objects. There is a functor `F` to the nerve of `CommGrp(Disc C)` whose underlying
functor is `D`, strictly, such that the group structure of `F(z)` is the pullback of the one of
`t(z)`. It is homotopic to `eilenbergMacLaneToCommGrp`. -/
theorem exists_commGrpFunctor_homotopyGroup [(discreteObjectsInclusion C).Monoidal]
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) (n + 2)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
    (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)) :
      (Δ[0] : SSet.{u}) ⟶ (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct _ t).map (evalAtVertex z C)))
    (D : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}))
    (hD : functionSpaceVertexEquiv _ C (D ≫ (truncatedObjects 0 C).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
    ∃ F : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶
        nerve (CommGrp (discreteObjectsCategory C)),
      F ≫ nerveMap (CommGrp.forget _) = D ≫ truncatedObjectsZeroToNerve C ∧
      AreHomotopic F (eilenbergMacLaneToCommGrp hC hEffective n) ∧
      ∀ (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2))) :
            (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
        {s' : C _⦋0⦌}
        {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2)))}
        (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
        [P'.fibreFunctor.Monoidal]
        (θ : P.fibreFunctorAt z ≅
          mapHomotopyCategory (pointSliceMap (evalAtVertex z C) _) ⋙ P'.fibreFunctor)
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
        [GrpObj (HomotopyCategory.mk (sliceValueAt z t))]
        (_ : letI := sphereEvaluationGrpObj hq' hlim'
          IsMonHom (homMk (cotensorEdgeAt z τ hq')))
        (h : (discreteObjectsInclusion C).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI := (discreteObjectsInclusion C).monObjObj (nerveEquiv (F.app (op ⦋0⦌) z)).X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X)
          (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨A, hA⟩ := exists_natIso_eilenbergMacLane_homotopyGroup hC hEffective n P hq hlim τ hτ ht
    _ hD
  let T := eilenbergMacLaneCommGrpFunctor hC hEffective n
  obtain ⟨ff⟩ : Nonempty (discreteObjectsInclusion C).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary
  have := ff.full
  have := ff.faithful
  let κ := IntervalCorrespondence.mapHomotopyCategoryCompIso D (truncatedObjects 0 C).ι
  let A' : T ⋙ CommGrp.forget _ ≅ mapHomotopyCategory D :=
    Functor.fullyFaithfulCancelRight (discreteObjectsInclusion C)
      (Functor.associator _ _ _ ≪≫ A ≪≫ κ)
  obtain ⟨T', B, hT', hB⟩ := exists_commGrpFunctor_of_iso A'
  let F : Z ⟶ nerve (CommGrp (discreteObjectsCategory C)) :=
    nerveAdjunction.unit.app Z ≫ nerveMap T'
  have hF : F ≫ nerveMap (CommGrp.forget _) = D ≫ truncatedObjectsZeroToNerve C := by
    have h₁ : nerveMap T' ≫ nerveMap (CommGrp.forget _) = nerveMap (mapHomotopyCategory D) := by
      rw [← hT']
      rfl
    exact ((Category.assoc _ _ _).trans (congrArg (nerveAdjunction.unit.app Z ≫ ·) h₁)).trans
      (nerveAdjunction.unit.naturality D).symm
  have hT : nerveAdjunction.unit.app Z ≫ nerveMap T = eilenbergMacLaneToCommGrp hC hEffective n :=
    unit_comp_transposed (E := Cat.of (CommGrp (discreteObjectsCategory C)))
      (eilenbergMacLaneToCommGrp hC hEffective n)
  refine ⟨F, hF, ?_, ?_⟩
  · rw [← hT]
    exact (areHomotopic_nerveMap_of_iso B.symm).comp_left _
  · intro z _ s' e' P' _ θ hq' hlim' _ hG h
    have hz : nerveEquiv (F.app (op ⦋0⦌) z) = T'.obj (HomotopyCategory.mk z) :=
      congrArg T'.obj (nerveAdjunction_unit_vertex z)
    have key {M : CommGrp (discreteObjectsCategory C)} (hM : M = T'.obj (HomotopyCategory.mk z))
        (h : (discreteObjectsInclusion C).obj M.X =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)) :
        letI := (discreteObjectsInclusion C).monObjObj M.X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion C).obj M.X) (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk (sliceValueAt z t)))
          (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
      subst hM
      let _ := (discreteObjectsInclusion C).monObjObj (T.obj (HomotopyCategory.mk z)).X
      let _ := (discreteObjectsInclusion C).monObjObj (T'.obj (HomotopyCategory.mk z)).X
      let _ := P'.fibreFunctor.monObjObj
        (HomotopyCategory.mk (sliceValueAt z t))
      have h₁ : (mapHomotopyCategory (D ≫ (truncatedObjects 0 C).ι)).obj (HomotopyCategory.mk z) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) :=
        congrArg HomotopyCategory.mk
          (((evalAtVertex_app_functionSpaceVertexEquiv _ z).symm).trans (congrArg _ hD))
      have h₂ := hA z P' θ hq' hlim' hG h₁
      let b := B.app (HomotopyCategory.mk z)
      have h₃ : IsMonHom ((discreteObjectsInclusion C).map b.inv.hom.hom.hom) := inferInstance
      have h₄ : (discreteObjectsInclusion C).map b.hom.hom.hom.hom ≫ eqToHom h =
          A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h₁ := by
        have h₆ : (discreteObjectsInclusion C).map (A'.hom.app (HomotopyCategory.mk z)) =
            A.hom.app (HomotopyCategory.mk z) ≫ 𝟙 _ :=
          (Functor.map_preimage _ _).trans (Category.id_comp _)
        exact map_comp_eqToHom (discreteObjectsInclusion C) (hB (HomotopyCategory.mk z))
          (h₆.trans (Category.comp_id _)) h h₁
      have h₅ : eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t) =
          (discreteObjectsInclusion C).map b.inv.hom.hom.hom ≫
            A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h₁ ≫ θ.hom.app (HomotopyCategory.mk t) := by
        refine comp_eq_of_inv ?_ h₄ _
        exact (((discreteObjectsInclusion C).map_comp _ _).symm.trans (congrArg (fun f ↦
          (discreteObjectsInclusion C).map f.hom.hom.hom) b.inv_hom_id)).trans
            ((discreteObjectsInclusion C).map_id _)
      exact h₅ ▸ isMonHom_comp h₃ h₂
    exact key hz h

end EilenbergMacLane

/-! ### Homotopy groups in families -/

section Family

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- **The pullback of slices and evaluation.** Let `P` be the pullback of slices of `Fun(Z, C)`
along `e : s ⟶ g`, and `P'` the pullback of slices of `C` along `e(z)`. Then evaluation at `z`
takes `s ×_g a` to `s(z) ×_{g(z)} a(z)`, naturally in `a`. -/
theorem SlicePullback.nonempty_fibreFunctorAt_iso (hC : AdmitsFiniteColimits C.op)
    {s g : ((ihom Z).obj C) _⦋0⦌} {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge)) (z : Z _⦋0⦌)
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    (he : (e.map (evalAtVertex z C)).edge = e'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge)) :
    Nonempty (P.fibreFunctorAt z ≅
      mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor) := by
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hF (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C) (hS : IsPullbackSquare S) :
      IsPullbackSquare (S ≫ evalAtVertex z C) :=
    SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC) hS z
  obtain ⟨θ₀⟩ := (P.areHomotopic_pointSliceMap _ hF he P').nonempty_mapHomotopyCategory_iso
  exact ⟨(IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫ θ₀ ≪≫
    IntervalCorrespondence.mapHomotopyCategoryCompIso _ _⟩

variable {n : ℕ} {x : ((ihom Z).obj C) _⦋0⦌}
  {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
  {b : Edge (overcategoryVertex (Edge.id x)) t}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
  {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}

/-- The homotopy group of an object of `Fun(Z, C)` is a quotient of any cotensor `x ^ Sⁿ`, evaluated
at any vertex of the sphere. -/
private theorem IsSphereHomotopyGroupFamily.exists_edge {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    (hb : IsSphereHomotopyGroupFamily n k b) (h : IsConstantConeMorphism x q κ)
    (hlim : IsLimitDiagram q) (k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    (∃ τ : Edge (cotensorEvaluation q h.inr_comp_target k') t,
      homMk (h.constantPoint k') ≫ homMk τ = homMk b ∧
        ∀ z, IsNConnective 1
          ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C))) ∧
      ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct x t).map (evalAtVertex z C)) := by
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q', κ', h', hlim', τ', hτb, hτ, ht⟩ := hb
  obtain ⟨i, hi⟩ := h.exists_iso_constantPoint_boundary hlim h' hlim' k' k
  obtain ⟨τ, hτ'⟩ := exists_edge_homMk' (i.hom ≫ homMk τ')
  refine ⟨⟨τ, by rw [hτ', ← Category.assoc, hi, hτb], fun z ↦ ?_⟩, ht⟩
  let E := mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) ⋙
    mapHomotopyCategory (evalAtVertex z C)
  exact (isNConnective_iff_of_commSq (E.mapIso i) (Iso.refl _) ((Category.comp_id _).trans
    ((congrArg E.map hτ').trans (E.map_comp _ _))) 1).2 (hτ z)

/-- The values at `z` of the truncation `x ^ Sⁿ ⟶ t` and of the base point `id_x ⟶ t`. -/
private theorem IsConstantConeMorphism.truncation_evalAtVertex (hC : ConnectivityAmbient C)
    (h : IsConstantConeMorphism x q κ) {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {τ : Edge (cotensorEvaluation q h.inr_comp_target k) t}
    (hτb : homMk (h.constantPoint k) ≫ homMk τ = homMk b)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct x t).map (evalAtVertex z C)))
    (z : Z _⦋0⦌) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm
      (cotensorEdgeAt z τ (h.comp (evalAtVertex z C)).inr_comp_target).edge) ∧
    homMk ((h.comp (evalAtVertex z C)).constantPoint k) ≫
      homMk (cotensorEdgeAt z τ (h.comp (evalAtVertex z C)).inr_comp_target) =
      homMk (slicePointAt z b) := by
  let F := evalAtVertex z C
  let : (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := pointSliceMap_cotensorEvaluation F
        h.inr_comp_target (h.comp (evalAtVertex z C)).inr_comp_target k
  let σ := (τ.map (pointSliceMap F x)).ofEq hs rfl
  have hσ₁ : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (σ.map (simplicialOvercategoryProjection _)) := by
    refine (isNConnective_iff_of_edge_eq ?_ _).1 (hτ z)
    exact (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F x) (op ⦋1⦌))
      τ.edge).symm
  have ht' : IsTruncatedObject 0 ((pointSliceMap F x).app (op ⦋0⦌) t) := by
    rw [← overcategoryVertex_overVertexEdgeStruct x t, pointSliceMap_overcategoryVertex]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 (ht z)
  refine ⟨(isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ σ).2
    ⟨ht', fun _ hz ↦ hC.isIso_nativePrecomposition_overcategory σ hσ₁ hz⟩, ?_⟩
  have key {D : SSet.{u}} {a a' b₁ b₁' c₁ : D _⦋0⦌} {f : Edge a b₁} {g : Edge b₁ c₁} {e : Edge a c₁}
      {f' : Edge a' b₁'} (ha : a = a') (hb : b₁ = b₁') (hf : f'.edge = f.edge)
      (H : homMk f ≫ homMk g = homMk e) :
      homMk f' ≫ homMk (g.ofEq hb rfl) = homMk (e.ofEq ha rfl) := by
    subst ha hb
    rw [Edge.ext hf]
    exact H
  exact key _ hs (h.comp_constantPoint_edge F k)
    (((mapHomotopyCategory (pointSliceMap F x)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (pointSliceMap F x)).map hτb))

/-- The pullback along the base points of a point `id_x ⟶ t` of the slice over `x` is the base point
of a functor `Z ⟶ C_*`. -/
private theorem SlicePullback.exists_basePointEdge_edge_eq_arrow
    {G : Z ⟶ (pointedObjects C : SSet.{u})}
    (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm (basePointEdge G).edge))
    {t : (simplicialOvercategory (SSet.const _ : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id _)) t) :
    ∃ L : Z ⟶ (pointedObjects C : SSet.{u}), (basePointEdge L).edge = (P.arrow b).edge := by
  refine exists_basePointEdge_edge_eq (fun z ↦ ?_) (P.arrow b)
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hfin := isFinal_basePointEdge_source G
  have i := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory.some
    |>.uniqueUpToIso ((SimplicialMap.isHFinal_iff_isFinal _).2
      (P.isFinal_functor_id hfin)).isTerminal_homotopyCategory.some
  have h₀ : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
  exact isFinal_of_nonempty_iso h₀ ⟨(mapHomotopyCategory (evalAtVertex z C)).mapIso i⟩

end Family

/-! ### The homotopy group functor of an ∞-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] [CartesianMonoidalCategory X.HomotopyCategory]
  [(discreteObjectsInclusion X).Monoidal]

/-- **The multiplication is induced by the comultiplication of the sphere.** Let `τ` be a map from
`x ^ Sⁿ⁺¹` to a group object `t` of the slice over `x`. For every map `c` which represents the
comultiplication of the sphere, with values in the wedge `W`, and the induced map
`m : x ^ W ⟶ x ^ Sⁿ⁺¹`, the multiplication of `t` is the only map `ν : t ⊗ t ⟶ t` for which the
composite `x ^ W ≅ x ^ Sⁿ⁺¹ ⊗ x ^ Sⁿ⁺¹ ⟶ t ⊗ t ⟶ t` is `m ≫ τ`. -/
@[expose] def IsInducedByComultiplication {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t)
    [GrpObj (HomotopyCategory.mk t)] : Prop :=
  ∀ ⦃W R : SSet.{u}⦄ [R.KanComplex] ⦃r : R _⦋0⦌⦄ ⦃i₁ i₂ : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ W⦄
    ⦃j : W ⟶ R⦄ ⦃c : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ R⦄ (hc : IsSphereComultiplication i₁ i₂ j r c)
    ⦃p : simplicialJoin (Δ[0] : SSet.{u}) W ⟶ C⦄ (hp : simplicialJoinInr _ _ ≫ p = SSet.const x)
    (hplim : IsLimitDiagram p)
    ⦃m : HomotopyCategory.mk
        (cotensorEvaluation p hp (i₁.app (op ⦋0⦌) (boundaryLastVertex (n + 1)))) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))⦄
    (_ : IsCotensorMap hp hplim hq hlim j hc.inl_app c hc.comul_app m)
    (ν : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶ HomotopyCategory.mk t),
    lift (cotensorMap hp hq hlim i₁ rfl) (cotensorMap hp hq hlim i₂ hc.inr_vertex) ≫
      (homMk τ ⊗ₘ homMk τ) ≫ ν = m ≫ homMk τ ↔ ν = μ[HomotopyCategory.mk t]

private theorem nerveEquiv_nerveMap_app {A B : Type u} [SmallCategory A] [SmallCategory B]
    (T : A ⥤ B) {v : (nerve A) _⦋0⦌} {w : (nerve B) _⦋0⦌} (h : (nerveMap T).app (op ⦋0⦌) v = w) {a : B}
    (hw : nerveEquiv w = a) : T.obj (nerveEquiv v) = a := by
  subst h hw
  rfl

/-- **HTT Proposition 7.2.2.12, clause (3), for the functor `πₙ₊₂`.** Let `X` be an ∞-topos and
`n ≥ 0`. Let `x` be the functor `(1 ⟶ x) ↦ x` on `EM_{n+2}(X)`, and let `b : id_x ⟶ t` be its
homotopy group `πₙ₊₂(x)`, formed in the slice of `Fun(EM_{n+2}(X), X)` over `x`. Let `P` be the
pullback along the base points `1 ⟶ x`, and `q` a limit cone which gives `x ^ Sⁿ⁺²`. There are a
truncation `τ : x ^ Sⁿ⁺² ⟶ t` and functors `L`, `D` and `F` on `EM_{n+2}(X)` such that

- `L` is the pullback of `b`, that is, the functor `πₙ₊₂` to pointed objects, and `D` is its
  underlying functor to the discrete objects;
- `F` is an equivalence to the nerve of `CommGrp(Disc X)`, homotopic to `eilenbergMacLaneToCommGrp`,
  and `D` is its underlying functor;
- for every `z : 1 ⟶ x(z)` the homotopy group `πₙ₊₂(x(z))`, the value `t(z)`, has a group structure
  for which `τ(z)` is a homomorphism. Its unit is the base point `b(z)`, its multiplication is
  induced by the comultiplication of the sphere, and the group structure of `F(z)` is its pullback
  along `z`: the identity of the object underlying `F(z)`, followed by the comparison `θ` with the
  pullback of `t(z)`, is a homomorphism.

The pair `(t, b)` exists by `IsInfinityTopos.exists_isSphereHomotopyGroupFamily`, and its values are
the homotopy groups of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) by
`IsSphereHomotopyGroupFamily.isSphereHomotopyGroup`. The isomorphism `θ` exists by
`SlicePullback.nonempty_fibreFunctorAt_iso`. -/
theorem IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {k : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (n + 2)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1})).obj X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (eilenbergMacLaneTargetVertex X (n + 2)))) t}
    (hb : IsSphereHomotopyGroupFamily (n + 2) k b)
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (n + 2)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (n + 2)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (n + 2)))
    (hlim : IsLimitDiagram q) :
    ∃ (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t)
      (L : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) ⟶ (pointedObjects X : SSet.{u + 1}))
      (D : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) ⟶
        (truncatedObjects 0 X : SSet.{u + 1}))
      (F : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) ⟶
        nerve (CommGrp (discreteObjectsCategory X))),
      (basePointEdge L).edge = (P.arrow b).edge ∧
      IsPointedHomotopyGroupFunctor (n + 2) k (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (n + 2))) L ∧
      D ≫ (truncatedObjects 0 X).ι = L ≫ pointedObjectsTarget X ∧
      F ≫ nerveMap (CommGrp.forget _) = D ≫ truncatedObjectsZeroToNerve X ∧
      AreHomotopic F (eilenbergMacLaneToCommGrp hX.connectivityAmbient hX.isEffectiveGroupoid n) ∧
      SimplicialMap.IsCategoricalEquivalence F ∧
      ∀ (z : (eilenbergMacLaneObjects X (n + 2) : SSet.{u + 1}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (n + 2))) :
            (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
        letI := sphereEvaluationGrpObj hq' hlim'
        ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
          IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
          homMk (slicePointAt z b) = toUnit _ ≫ η ∧
          IsInducedByComultiplication hq' hlim' (cotensorEdgeAt z τ hq') ∧
          ∃ h : (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
              (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
          ∀ {s' : X _⦋0⦌} {e' : Edge s'
              ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (n + 2)))}
            (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
            [P'.fibreFunctor.Monoidal]
            (θ : P.fibreFunctorAt z ≅
              mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
            letI := (discreteObjectsInclusion X).monObjObj (nerveEquiv (F.app (op ⦋0⦌) z)).X
            letI := P'.fibreFunctor.monObjObj
              (HomotopyCategory.mk (sliceValueAt z t))
            IsMonHom (M := (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X)
              (N := P'.fibreFunctor.obj
                (HomotopyCategory.mk (sliceValueAt z t)))
              (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (n + 2)
  let G : Z ⟶ (pointedObjects X : SSet.{u + 1}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  have hC := hX.connectivityAmbient
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨⟨τ, hτb, hτ⟩, ht⟩ := hb.exists_edge h hlim (boundaryLastVertex (n + 1 + 1))
  obtain ⟨L, hLb⟩ := P.exists_basePointEdge_edge_eq_arrow b
  have hL : IsPointedHomotopyGroupFunctor (n + 2) k G L := ⟨t, b, hb, P, .of_edge_eq hLb⟩
  let D : Z ⟶ (truncatedObjects 0 X : SSet.{u + 1}) := Subcomplex.lift (L ≫ pointedObjectsTarget X)
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ hL.isTruncatedObject_zero hC z)
  have hD : D ≫ (truncatedObjects 0 X).ι = L ≫ pointedObjectsTarget X := Subcomplex.lift_ι _ _
  have hD' : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  obtain ⟨F, hF, hF', hFG⟩ := exists_commGrpFunctor_homotopyGroup hC hX.isEffectiveGroupoid n P
    hq hlim τ hτ ht D hD'
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  refine ⟨τ, L, D, F, hLb, hL, hD, hF, hF',
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_of_areHomotopic hF'.symm
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
          (hX.isCategoricalEquivalence_eilenbergMacLaneToCommGrp n))), fun z _ hq' hlim' ↦ ?_⟩
  obtain ⟨hloc, hb'⟩ := h.truncation_evalAtVertex hC hτb hτ ht z
  let _ := sphereEvaluationGrpObj hq' hlim'
  obtain ⟨E, hE, -⟩ := hX.existsUnique_grpObj_sphereHomotopyGroup hq' hlim' hloc
  have hFz : (discreteObjectsInclusion X).obj (nerveEquiv (F.app (op ⦋0⦌) z)).X =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) := by
    have h₀ : (nerveMap (CommGrp.forget (discreteObjectsCategory X))).app (op ⦋0⦌)
        (F.app (op ⦋0⦌) z) = (truncatedObjectsZeroToNerve X).app (op ⦋0⦌) (D.app (op ⦋0⦌) z) :=
      congrArg (fun f : Z ⟶ nerve (discreteObjectsCategory X) ↦ f.app (op ⦋0⦌) z) hF
    have h₁ : (nerveEquiv (F.app (op ⦋0⦌) z)).X = HomotopyCategory.mk (D.app (op ⦋0⦌) z) :=
      nerveEquiv_nerveMap_app (CommGrp.forget (discreteObjectsCategory X)) h₀
        (nerveAdjunction_unit_vertex _)
    exact (congrArg (discreteObjectsInclusion X).obj h₁).trans (congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv _ z).symm).trans (congrArg _ hD')))
  exact ⟨E, hE, (h.comp (evalAtVertex z X)).homMk_basePoint_eq hlim' hb' hE,
    fun _ _ _ _ _ _ _ _ hc _ hp hplim _ hm ν ↦
      hX.sphereHomotopyGroup_mul_iff hc hq' hlim' hp hplim hm hloc hE ν,
    hFz, fun P' _ θ ↦ hFG z P' θ hq' hlim' hE hFz⟩

end InfinityTopos

end

end HigherToposTheory
