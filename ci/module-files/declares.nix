{ lib, ... }:
{
  options.fromFile = lib.mkOption {
    type = lib.types.int;
    default = 0;
  };
  config.fromFile = 2;
}
